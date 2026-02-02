import argparse, re
from pathlib import Path

ACQ_RE = re.compile(r"\(define-fun (acq_t\d+_l-?\d+_m\d+) \(\) Bool\s+(true|false)\)", re.IGNORECASE)
REL_RE = re.compile(r"\(define-fun (rel_t\d+_l-?\d+_m\d+) \(\) Bool\s+(true|false)\)", re.IGNORECASE)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--solver_out", required=True)
    args = ap.parse_args()
    out = Path(args.solver_out).read_text(encoding="utf-8", errors="ignore")
    if "sat" not in out.lower():
        print("No SAT model found.")
        return
    acqs = {m.group(1): (m.group(2).lower() == "true") for m in ACQ_RE.finditer(out)}
    rels = {m.group(1): (m.group(2).lower() == "true") for m in REL_RE.finditer(out)}
    print("=== Witness θ (true vars) ===")
    for k,v in sorted(acqs.items()):
        if v: print(" ", k)
    for k,v in sorted(rels.items()):
        if v: print(" ", k)

if __name__ == "__main__":
    main()
