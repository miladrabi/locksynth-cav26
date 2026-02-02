from __future__ import annotations
import ast
from typing import Any, Dict

ALLOWED_NODES = {
    ast.Expression, ast.BinOp, ast.UnaryOp, ast.BoolOp, ast.Compare,
    ast.Name, ast.Load, ast.Constant,
    ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod,
    ast.And, ast.Or, ast.Not,
    ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt, ast.GtE,
    ast.USub,
    ast.IfExp,
    ast.Call,
}

ALLOWED_FUNCS = {
    "ite": lambda c,t,e: t if c else e,
    "min": min,
    "max": max,
}

def _check(node: ast.AST) -> None:
    if type(node) not in ALLOWED_NODES:
        raise ValueError(f"Disallowed expression node: {type(node).__name__}")
    for ch in ast.iter_child_nodes(node):
        _check(ch)
    if isinstance(node, ast.Call):
        if not isinstance(node.func, ast.Name) or node.func.id not in ALLOWED_FUNCS:
            raise ValueError("Only calls to ite/min/max are allowed")

def eval_expr(expr: str, env: Dict[str, Any]) -> Any:
    expr = expr.strip()
    if expr == "":
        return True
    tree = ast.parse(expr, mode="eval")
    _check(tree)
    code = compile(tree, "<expr>", "eval")
    loc = dict(ALLOWED_FUNCS)
    loc.update(env)
    return eval(code, {"__builtins__": {}}, loc)
