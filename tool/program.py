from __future__ import annotations
from dataclasses import dataclass
from typing import Dict, List, Any, Tuple
import json
from .expr import eval_expr

VarSort = str

@dataclass(frozen=True)
class VarDecl:
    name: str
    sort: VarSort
    lo: int | None = None
    hi: int | None = None
    init: Any | None = None

@dataclass(frozen=True)
class Edge:
    src: int
    dst: int
    guard: str
    updates: Dict[str, str]

@dataclass
class Thread:
    tid: int
    locations: List[int]
    init_loc: int
    halt_locs: List[int]
    locals: List[VarDecl]
    edges: List[Edge]

@dataclass
class Program:
    nthreads: int
    shared: List[VarDecl]
    locks: int
    threads: List[Thread]

    @staticmethod
    def from_json(path: str) -> "Program":
        with open(path, "r", encoding="utf-8") as f:
            obj = json.load(f)
        nthreads = int(obj["nthreads"])
        locks = int(obj["locks"])
        shared = [VarDecl(**v) for v in obj.get("shared_vars", [])]
        threads: List[Thread] = []
        for tid, t in enumerate(obj["threads"], start=1):
            locals_ = [VarDecl(**v) for v in t.get("locals", [])]
            edges = [Edge(src=e["src"], dst=e["dst"], guard=e.get("guard","True"), updates=e.get("updates", {}))
                     for e in t.get("transitions", [])]
            threads.append(Thread(
                tid=tid,
                locations=list(t["locations"]),
                init_loc=int(t["init_location"]),
                halt_locs=list(t.get("halt_locations", [])),
                locals=locals_,
                edges=edges
            ))
        return Program(nthreads=nthreads, shared=shared, locks=locks, threads=threads)

def enumerate_states(prog: Program) -> List[Dict[str, Any]]:
    domains: List[Tuple[str, List[Any]]] = []

    for th in prog.threads:
        domains.append((f"pc_t{th.tid}", list(th.locations)))

    for th in prog.threads:
        for v in th.locals:
            key = f"{v.name}_t{th.tid}"
            if v.sort == "Bool":
                dom = [False, True]
            else:
                if v.lo is None or v.hi is None:
                    raise ValueError(f"Int var {key} must have bounds")
                dom = list(range(int(v.lo), int(v.hi)+1))
            domains.append((key, dom))

    for v in prog.shared:
        if v.sort == "Bool":
            dom = [False, True]
        else:
            if v.lo is None or v.hi is None:
                raise ValueError(f"Int var {v.name} must have bounds")
            dom = list(range(int(v.lo), int(v.hi)+1))
        domains.append((v.name, dom))

    for mid in range(1, prog.locks+1):
        domains.append((f"owner_m{mid}", list(range(0, prog.nthreads+1))))

    keys = [k for k,_ in domains]
    alls: List[Dict[str, Any]] = []
    import itertools
    for vals in itertools.product(*[dom for _,dom in domains]):
        alls.append(dict(zip(keys, vals)))
    return alls

def state_key(st: Dict[str, Any]) -> Tuple:
    return tuple(sorted(st.items()))

def eval_guard(guard: str, st: Dict[str, Any]) -> bool:
    return bool(eval_expr(guard, st))

def apply_updates(upd: Dict[str, str], st: Dict[str, Any]) -> Dict[str, Any]:
    ns = dict(st)
    for k, expr in upd.items():
        ns[k] = eval_expr(expr, st)
    return ns
