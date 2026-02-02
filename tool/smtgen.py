from __future__ import annotations
from typing import Dict, List, Tuple, Any
from .program import Program, enumerate_states, state_key, eval_guard, apply_updates
from .locks import phi_correct_smt, smt_and, smt_or, implies
from .formula import HyperFormula
from .expr import eval_expr
from pprint import pprint

def declare_placement(prog: Program) -> List[str]:
    out=[]
    for th in prog.threads:
        tid=th.tid
        for l in th.locations:
            for mid in range(1, prog.locks+1):
                out.append(f"(declare-fun acq_t{tid}_l{l}_m{mid} () Bool)")
                out.append(f"(declare-fun rel_t{tid}_l{l}_m{mid} () Bool)")
                out.append(f"(declare-fun holds_t{tid}_l{l}_m{mid} () Bool)")
    for mid in range(1, prog.locks+1):
        out.append(f"(declare-fun r_m{mid} () Int)")
    return out

def eval_p_on_pair(p: str, s: Dict[str,Any], t: Dict[str,Any]) -> bool:
    env={}
    for k,v in s.items():
        env[f"{k}@1"]=v
        env[f"{k}_1"]=v
    for k,v in t.items():
        env[f"{k}@2"]=v
        env[f"{k}_2"]=v
    return bool(eval_expr(p, env))

def build_parametric_successors(prog: Program, states: List[Dict[str,Any]]) -> Dict[int, List[Tuple[int,str]]]:
    print("#################### BUILD_PARAMETRIC_SUCCESSORS ####################")
    # A hashtable from states to their indices
    idx = {state_key(st): k for k,st in enumerate(states)}
    succ: Dict[int, List[Tuple[int,str]]] = {i: [] for i in range(len(states))}

    for i, st in enumerate(states):
        for th in prog.threads:
            tid=th.tid
            pc = st[f"pc_t{tid}"]
            for e in th.edges:
                if e.src != pc:
                    continue
                if not eval_guard(e.guard, st):
                    continue
                ns = dict(st)
                ns[f"pc_t{tid}"]=e.dst
                ns = apply_updates(e.updates, ns)

                theta_conds: List[str] = []
                for mid in range(1, prog.locks+1):
                    acq = f"acq_t{tid}_l{e.src}_m{mid}"
                    rel = f"rel_t{tid}_l{e.src}_m{mid}"
                    owner_before = int(st[f"owner_m{mid}"])
                    owner_after = int(ns.get(f"owner_m{mid}", owner_before))

                    theta_conds.append(f"(= {owner_after} (ite {acq} {tid} (ite {rel} 0 {owner_before})))")
                    theta_conds.append(implies(acq, f"(= {owner_before} 0)"))
                    ns[f"owner_m{mid}"]=owner_after

                j = idx.get(state_key(ns))
                if j is not None:
                    succ[i].append((j, smt_and(theta_conds) if theta_conds else "true"))

            if pc in th.halt_locs:
                j = idx[state_key(st)]
                succ[i].append((j, "true"))
    
    print("#################### THE END ####################")
    return succ

def emit_smt(prog: Program, formula: HyperFormula) -> str:
    if formula.traces != ["forall","exists"]:
        raise ValueError("PoC supports traces exactly [\"forall\",\"exists\"] (∀π ∃π').")

    states = enumerate_states(prog)
    n = len(states)
    succ = build_parametric_successors(prog, states)

    init_indices=[]
    for i, st in enumerate(states):
        ok=True
        for th in prog.threads:
            if st[f"pc_t{th.tid}"] != th.init_loc:
                ok=False
        for v in prog.shared:
            if v.init is not None and st[v.name] != v.init:
                ok=False
        for th in prog.threads:
            for lv in th.locals:
                key=f"{lv.name}_t{th.tid}"
                if lv.init is not None and st[key] != lv.init:
                    ok=False
        for mid in range(1, prog.locks+1):
            if st[f"owner_m{mid}"] != 0:
                ok=False
        if ok:
            init_indices.append(i)
    if not init_indices:
        raise ValueError("No initial states found. Check bounds/inits.")

    lines: List[str] = []
    lines.append("(set-logic AUFLIA)")
    lines.append("; ∃θ,∃T. phi_correct(θ) ∧ stuttering ∀∃-simulation certificate for G(p)")
    lines.append("")
    lines += declare_placement(prog)
    lines.append("")
    lines.append(f"(assert {phi_correct_smt(prog)})")
    lines.append("")

    for i in range(n):
        for j in range(n):
            lines.append(f"(declare-fun T_{i}_{j} () Bool)")
    lines.append("")

    # p must hold on related pairs
    for i,s in enumerate(states):
        for j,t in enumerate(states):
            if not eval_p_on_pair(formula.p, s, t):
                lines.append(f"(assert (=> T_{i}_{j} false))")

    # step constraints
    for i in range(n):
        for j in range(n):
            for (ip, cond_ip) in succ[i]:
                if formula.traj == "exists":
                    disj=[]
                    for (jp, cond_jp) in succ[j]:
                        disj.append(smt_and([cond_jp, f"T_{ip}_{jp}"]))
                    rhs = smt_or(disj)
                    lines.append(f"(assert (=> (and T_{i}_{j} {cond_ip}) {rhs}))")
                else:
                    for (jp, cond_jp) in succ[j]:
                        disj2=[]
                        for (jpp, cond_jpp) in succ[jp]:
                            disj2.append(smt_and([cond_jpp, f"T_{ip}_{jpp}"]))
                        rhs2 = smt_or(disj2)
                        lines.append(f"(assert (=> (and T_{i}_{j} {cond_ip} {cond_jp}) {rhs2}))")

    for i0 in init_indices:
        lines.append(f"(assert {smt_or([f'T_{i0}_{j0}' for j0 in init_indices])})")

    lines.append("(check-sat)")
    lines.append("(get-model)")
    return "\n".join(lines)
