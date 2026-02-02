import argparse
from pathlib import Path
from .program import Program, enumerate_states
from .formula import HyperFormula
from .smtgen import emit_smt, build_parametric_successors
from pprint import pprint

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--program", required=True)
    ap.add_argument("--formula", required=True)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    prog = Program.from_json(args.program)
    
    states = enumerate_states(prog)
    print(len(states))
    # fml = HyperFormula.from_json(args.formula)domi

    # smt2 = emit_smt(prog, fml)
    # Path(args.out).write_text(smt2, encoding="utf-8")
    # print(f"Wrote {args.out} ({len(smt2.splitlines())} lines).")

if __name__ == "__main__":
    main()
