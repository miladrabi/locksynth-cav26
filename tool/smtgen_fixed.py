from __future__ import annotations

from typing import Dict, List, Tuple, Any, DefaultDict
from collections import defaultdict

from .program import Program, enumerate_states, state_key, eval_guard, apply_updates
from .locks import phi_correct_smt, smt_and, smt_or, implies
from .formula import HyperFormula
from .expr import eval_expr

###############################################################################
# This file generates a single SMT2 instance for unbounded synthesis/verification
# of the safety fragment:
#    ∀π ∃π'  (E/A)traj . G(p)
# where p is a non-temporal relational predicate over observations of two traces.
#
# The SMT instance searches for:
#   (i) a global lock placement θ (the acq/rel booleans), and
#  (ii) an inductive certificate relation T ⊆ S×S
# such that:
#   - T implies p pointwise,
#   - T is closed under the appropriate trajectory semantics (exists/forall),
#   - every initial state on the left is related to some initial state on the right,
#   - θ satisfies the paper's lock-placement well-formedness constraints (phi_correct).
#
# Important fix vs. the previous version:
#   owner updates depend on θ, so successor computation must not "commit" to a
#   concrete next owner when enumerating successors. Instead, each candidate edge
#   (s -> s') is labeled by a *pure SMT condition* over θ that holds iff that edge
#   is enabled under θ.
###############################################################################


def declare_placement(prog: Program) -> List[str]:
    out: List[str] = []
    for th in prog.threads:
        tid = th.tid
        for l in th.locations:
            for mid in range(1, prog.locks + 1):
                out.append(f"(declare-fun acq_t{tid}_l{l}_m{mid} () Bool)")
                out.append(f"(declare-fun rel_t{tid}_l{l}_m{mid} () Bool)")
                out.append(f"(declare-fun holds_t{tid}_l{l}_m{mid} () Bool)")
    for mid in range(1, prog.locks + 1):
        out.append(f"(declare-fun r_m{mid} () Int)")
    return out


def eval_p_on_pair(p: str, s: Dict[str, Any], t: Dict[str, Any]) -> bool:
    env: Dict[str, Any] = {}
    for k, v in s.items():
        env[f"{k}@1"] = v
        env[f"{k}_1"] = v
    for k, v in t.items():
        env[f"{k}@2"] = v
        env[f"{k}_2"] = v
    return bool(eval_expr(p, env))


def _match_non_owner_vars(base: Dict[str, Any], cand: Dict[str, Any]) -> bool:
    for k, v in base.items():
        if k.startswith("owner_m"):
            continue
        if cand.get(k) != v:
            return False
    return True


def _owner_cond_for_lock(tid: int, src_loc: int, mid: int, owner_before: int, owner_after: int) -> str:
    acq = f"acq_t{tid}_l{src_loc}_m{mid}"
    rel = f"rel_t{tid}_l{src_loc}_m{mid}"

    # Instrumented lock semantics (step-level):
    #   owner' = ite(acq, tid, ite(rel, 0, owner))
    upd = f"(= {owner_after} (ite {acq} {tid} (ite {rel} 0 {owner_before})))"

    # Side-conditions for acquiring/releasing at this step:
    acq_ok = implies(acq, f"(= {owner_before} 0)")
    rel_ok = implies(rel, f"(= {owner_before} {tid})")
    return smt_and([upd, acq_ok, rel_ok])


def build_parametric_successors(prog: Program, states: List[Dict[str, Any]]) -> Dict[int, List[Tuple[int, str]]]:
    """
    Build explicit global interleaving successor relation:
      succ[i] = [(j, Cond_θ(i->j)), ...]
    where Cond_θ is a Boolean SMT expression over θ (acq/rel vars).

    Each global step fires exactly one enabled local edge of one thread.
    Trajectory-stuttering is handled separately (not a system transition).
    """
    # Bucket states by non-owner projection to avoid O(n^2) matching.
    def proj_key(st: Dict[str, Any]) -> Tuple[Tuple[str, Any], ...]:
        return tuple(sorted((k, v) for k, v in st.items() if not k.startswith("owner_m")))

    buckets: DefaultDict[Tuple[Tuple[str, Any], ...], List[int]] = defaultdict(list)
    for j, st in enumerate(states):
        buckets[proj_key(st)].append(j)

    succ_map: Dict[int, DefaultDict[int, List[str]]] = {i: defaultdict(list) for i in range(len(states))}

    for i, st in enumerate(states):
        for th in prog.threads:
            tid = th.tid
            pc = st[f"pc_t{tid}"]

            for e in th.edges:
                if e.src != pc:
                    continue
                if not eval_guard(e.guard, st):
                    continue

                # Deterministic next values for all non-owner vars:
                base = dict(st)
                base[f"pc_t{tid}"] = e.dst
                base = apply_updates(e.updates, base)

                for j in buckets.get(proj_key(base), []):
                    stp = states[j]
                    if not _match_non_owner_vars(base, stp):
                        continue

                    lock_conds: List[str] = []
                    for mid in range(1, prog.locks + 1):
                        ob = int(st[f"owner_m{mid}"])
                        oa = int(stp[f"owner_m{mid}"])
                        lock_conds.append(_owner_cond_for_lock(tid, e.src, mid, ob, oa))

                    cond = smt_and(lock_conds) if lock_conds else "true"
                    succ_map[i][j].append(cond)

            # If this thread is halted, it contributes no outgoing local edges, but other
            # threads may still move. We do not add global stutter edges here.

    # OR conditions for same edge
    succ: Dict[int, List[Tuple[int, str]]] = {i: [] for i in range(len(states))}
    for i in range(len(states)):
        for j, conds in succ_map[i].items():
            succ[i].append((j, smt_or(conds)))
    return succ


def _traj_succ(succ_sys: Dict[int, List[Tuple[int, str]]], i: int) -> List[Tuple[int, str]]:
    # A trajectory can stutter a trace (stay at same position without a system step).
    out = list(succ_sys.get(i, []))
    out.append((i, "true"))
    return out


def emit_smt(prog: Program, formula: HyperFormula) -> str:
    if formula.traces != ["forall", "exists"]:
        raise ValueError('PoC supports traces exactly ["forall","exists"] (∀π ∃π\').')

    states = enumerate_states(prog)
    n = len(states)
    succ_sys = build_parametric_successors(prog, states)

    # Initial indices
    init_indices: List[int] = []
    for i, st in enumerate(states):
        ok = True
        for th in prog.threads:
            if st[f"pc_t{th.tid}"] != th.init_loc:
                ok = False
        for v in prog.shared:
            if v.init is not None and st[v.name] != v.init:
                ok = False
        for th in prog.threads:
            for lv in th.locals:
                key = f"{lv.name}_t{th.tid}"
                if lv.init is not None and st[key] != lv.init:
                    ok = False
        for mid in range(1, prog.locks + 1):
            if st[f"owner_m{mid}"] != 0:
                ok = False
        if ok:
            init_indices.append(i)
    if not init_indices:
        raise ValueError("No initial states found. Check bounds/inits.")

    lines: List[str] = []
    lines.append("(set-logic AUFLIA)")
    lines.append("; ∃θ,∃T. phi_correct(θ) ∧ unbounded async certificate for G(p)")
    lines.append("")
    lines += declare_placement(prog)
    lines.append("")
    lines.append(f"(assert {phi_correct_smt(prog)})")
    lines.append("")

    for i in range(n):
        for j in range(n):
            lines.append(f"(declare-fun T_{i}_{j} () Bool)")
    lines.append("")

    # Pointwise safety: T(i,j) -> p(i,j)
    for i, s in enumerate(states):
        for j, t in enumerate(states):
            if not eval_p_on_pair(formula.p, s, t):
                lines.append(f"(assert (=> T_{i}_{j} false))")

    # Inductiveness w.r.t. the trajectory semantics
    for i in range(n):
        left_sys = succ_sys.get(i, [])
        for j in range(n):
            if formula.traj == "exists":
                # For every left system step i->i', match by some right trajectory step j=>j'
                for (ip, cond_ip) in left_sys:
                    choices: List[str] = []
                    for (jp, cond_jp) in _traj_succ(succ_sys, j):
                        choices.append(smt_and([cond_jp, f"T_{ip}_{jp}"]))
                    lines.append(f"(assert (=> (and T_{i}_{j} {cond_ip}) {smt_or(choices)}))")
            else:
                # Universal trajectory: closure under all possible stutter/step actions
                # left-only action (right stutters)
                for (ip, cond_ip) in left_sys:
                    lines.append(f"(assert (=> (and T_{i}_{j} {cond_ip}) T_{ip}_{j}))")
                # right-only action (left stutters)
                for (jp, cond_jp) in succ_sys.get(j, []):
                    lines.append(f"(assert (=> (and T_{i}_{j} {cond_jp}) T_{i}_{jp}))")
                # both advance
                for (ip, cond_ip) in left_sys:
                    for (jp, cond_jp) in succ_sys.get(j, []):
                        lines.append(f"(assert (=> (and T_{i}_{j} {cond_ip} {cond_jp}) T_{ip}_{jp}))")

    # Init coverage: for each initial left state, some initial right state is related
    for i0 in init_indices:
        lines.append(f"(assert {smt_or([f'T_{i0}_{j0}' for j0 in init_indices])})")

    lines.append("(check-sat)")
    lines.append("(get-model)")
    return "\n".join(lines)
