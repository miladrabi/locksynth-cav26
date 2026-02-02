from __future__ import annotations
from typing import Dict, List, Tuple, Set
from .program import Program

def compute_pre(prog: Program) -> Dict[Tuple[int,int], Set[int]]:
    pre: Dict[Tuple[int,int], Set[int]] = {}
    for th in prog.threads:
        for l in th.locations:
            pre[(th.tid, l)] = set()
        for e in th.edges:
            pre[(th.tid, e.dst)].add(e.src)
    return pre

def smt_and(xs: List[str]) -> str:
    if not xs: return "true"
    if len(xs)==1: return xs[0]
    return f"(and {' '.join(xs)})"

def smt_or(xs: List[str]) -> str:
    if not xs: return "false"
    if len(xs)==1: return xs[0]
    return f"(or {' '.join(xs)})"

def implies(a: str, b: str) -> str:
    return f"(=> {a} {b})"

def phi_correct_smt(prog: Program, cand_locs: Dict[int,List[int]]|None=None) -> str:
    cand = {th.tid: list(th.locations) for th in prog.threads}
    if cand_locs:
        for tid, locs in cand_locs.items():
            cand[int(tid)] = list(locs)
    pre = compute_pre(prog)

    parts: List[str] = []

    # φ_holds
    eqs: List[str] = []
    for th in prog.threads:
        tid = th.tid
        for l in cand[tid]:
            pres = sorted(pre[(tid,l)])
            for mid in range(1, prog.locks+1):
                holds = f"holds_t{tid}_l{l}_m{mid}"
                acq = f"acq_t{tid}_l{l}_m{mid}"
                rel = f"rel_t{tid}_l{l}_m{mid}"
                if l == th.init_loc:
                    eqs.append(f"(= {holds} {acq})")
                else:
                    pre_conjs = [smt_and([f"holds_t{tid}_l{lp}_m{mid}", f"(not rel_t{tid}_l{lp}_m{mid})"]) for lp in pres]
                    left = smt_and(pre_conjs) if pre_conjs else "false"
                    right = smt_and([acq, f"(not {rel})"])
                    eqs.append(f"(= {holds} {smt_or([left,right])})")
    parts.append(smt_and(eqs))

    # well-formed
    wf=[]
    for th in prog.threads:
        tid=th.tid
        for l in cand[tid]:
            for mid in range(1, prog.locks+1):
                wf.append(f"(not (and acq_t{tid}_l{l}_m{mid} rel_t{tid}_l{l}_m{mid}))")
    parts.append(smt_and(wf))

    # non-reentrancy + release discipline
    nr=[]
    for th in prog.threads:
        tid=th.tid
        for l in cand[tid]:
            pres=sorted(pre[(tid,l)])
            for mid in range(1, prog.locks+1):
                acq=f"acq_t{tid}_l{l}_m{mid}"
                rel=f"rel_t{tid}_l{l}_m{mid}"
                no_hold_pre = smt_and([f"(not holds_t{tid}_l{lp}_m{mid})" for lp in pres]) if pres else "true"
                nr.append(implies(acq, no_hold_pre))
                some_hold_pre = smt_and([f"holds_t{tid}_l{lp}_m{mid}" for lp in pres]) if pres else "false"
                nr.append(implies(rel, smt_or([acq, some_hold_pre])))
    parts.append(smt_and(nr))

    # all-release at halt
    ar=[]
    for th in prog.threads:
        tid=th.tid
        for l in th.halt_locs:
            if l not in cand[tid]:
                continue
            for mid in range(1, prog.locks+1):
                ar.append(f"(not holds_t{tid}_l{l}_m{mid})")
    parts.append(smt_and(ar))

    # ranking + deadlock-freedom
    k=prog.locks
    rk=[]
    for mid in range(1,k+1):
        rk.append(f"(and (<= 1 r_m{mid}) (<= r_m{mid} {k}))")
    if k>=2:
        rk.append(f"(distinct {' '.join([f'r_m{mid}' for mid in range(1,k+1)])})")
    parts.append(smt_and(rk))

    df=[]
    for th in prog.threads:
        tid=th.tid
        for l in cand[tid]:
            pres=sorted(pre[(tid,l)])
            for mj in range(1,k+1):
                acq=f"acq_t{tid}_l{l}_m{mj}"
                inner=[]
                for mr in range(1,k+1):
                    if mr==mj:
                        continue
                    for lp in pres:
                        inner.append(implies(f"holds_t{tid}_l{lp}_m{mr}", f"(< r_m{mr} r_m{mj})"))
                df.append(implies(acq, smt_and(inner) if inner else "true"))
    parts.append(smt_and(df))

    return smt_and(parts)
