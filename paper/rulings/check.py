#!/usr/bin/env python3
"""Run the split-quadric Lean proof against its pinned research checkout."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile


REVISION = "cd3501fdf1a100e59eb57b2bb77d32f954801288"
HERE = Path(__file__).resolve().parent
PROOFS = ("RulingPairing", "RulingIncidence", "RulingKernel")


def main():
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 check.py /path/to/HodgeConjecture")
    research = Path(sys.argv[1]).resolve()
    revision = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=research, text=True
    ).strip()
    if revision != REVISION:
        raise SystemExit(f"Expected research revision {REVISION}, found {revision}")
    subprocess.run(["git", "diff", "--exit-code", "--quiet", "HEAD", "--",
                    "HodgeConjecture", "lake-manifest.json", "lean-toolchain",
                    "lakefile.lean"], cwd=research, check=True)

    targets = sorted({
        line.split()[-1]
        for module in PROOFS
        for line in (HERE / f"{module}.lean").read_text().splitlines()
        if line.startswith("public import HodgeConjecture.")
    })
    subprocess.run(["lake", "--no-cache", "build", *targets], cwd=research, check=True)
    path = subprocess.check_output(
        ["lake", "--no-cache", "env", "printenv", "LEAN_PATH"],
        cwd=research, text=True
    ).strip()
    with tempfile.TemporaryDirectory(prefix="rulings-") as work:
        env = dict(os.environ, LEAN_PATH=work + os.pathsep + path)
        for module in (*PROOFS, "VerifyRulings"):
            print(f"Checking {module}", flush=True)
            subprocess.run(
                ["lean", "-o", str(Path(work) / f"{module}.olean"), f"{module}.lean"],
                cwd=HERE, env=env, check=True
            )


if __name__ == "__main__":
    main()
