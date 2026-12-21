#!/usr/bin/env python3
"""Axiom audit: every advertised theorem depends only on the three standard axioms.

Writes a temporary Lean file that imports the library and runs `#print axioms` for each theorem
below, elaborates it with `lake env lean`, and checks the output. Build the library first
(`lake build`).

Usage: python3 scripts/axiom_audit.py   (set LAKE to the lake binary if it is not on the PATH)
Exit status: 0 when every theorem passes, 1 otherwise.
"""
from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}

# The main results and the statements they rest on, as stated in `InfiniteVolume/Frozen/`.
THEOREMS = [
    "InfiniteVolume.invariant_gibbs_dynamics",     # Theorem 1.1
    "InfiniteVolume.gibbs_tail_estimate",          # Theorem 1.3
    "InfiniteVolume.exists_gibbs_coupling",        # Proposition 3.11 (coupling)
    "InfiniteVolume.periodic_flow",                # the periodic flow
    "InfiniteVolume.gibbs_characterization",       # μ_L is a probability measure with density (1.4)
    "InfiniteVolume.gff_characterization",         # g_L is the law of the series (1.3)
    "InfiniteVolume.gff_series_converges_ae",      # the series (1.3) converges almost surely
    "InfiniteVolume.maximum_tail_estimate",        # Lemma 2.7
    "InfiniteVolume.kolmogorov_continuity_estimate",  # Lemma 2.8
]


def main() -> int:
    lake = os.environ.get("LAKE", "lake")
    source = "import InfiniteVolume\n\n" + "".join(f"#print axioms {name}\n" for name in THEOREMS)
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp) / "AxiomAudit.lean"
        probe.write_text(source, encoding="utf-8")
        result = subprocess.run([lake, "env", "lean", str(probe)], cwd=ROOT, capture_output=True, text=True)
    output = result.stdout + result.stderr
    if result.returncode != 0:
        print(output)
        print("axiom_audit: FAIL (Lean reported an error; is the library built?)")
        return 1
    verdicts = {}
    for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output):
        verdicts[name] = {a.strip() for a in axioms.split(",") if a.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", output):
        verdicts[name] = set()
    failed = False
    for name in THEOREMS:
        axioms = verdicts.get(name)
        if axioms is None:
            print(f"FAIL {name}: no axiom report")
            failed = True
        elif axioms - STANDARD:
            print(f"FAIL {name}: {sorted(axioms)}")
            failed = True
        else:
            print(f"ok   {name}: {sorted(axioms)}")
    print(f"axiom_audit: {'FAIL' if failed else 'OK'} ({len(THEOREMS)} theorems)")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
