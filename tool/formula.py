from __future__ import annotations
from dataclasses import dataclass
from typing import List, Literal
import json

TraceQ = Literal["forall","exists"]
TrajQ = Literal["forall","exists"]

@dataclass
class HyperFormula:
    traces: List[TraceQ]
    traj: TrajQ
    p: str

    @staticmethod
    def from_json(path: str) -> "HyperFormula":
        with open(path,"r",encoding="utf-8") as f:
            obj=json.load(f)
        return HyperFormula(traces=list(obj["traces"]), traj=obj["traj"], p=str(obj["p"]))
