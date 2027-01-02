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


# The two projects share the HodgeConjecture root. Use a private module
# tree for this check. Imported research objects are read-only inputs.
RELATIVE = (
    "Cycles/GeometricFiberPoints",
    "Cycles/DoubleFiber",
    "Cycles/GraphPoint",
    "Cycles/FiniteBoundary",
    "Cycles/TopCoordinates",
    "Correspondence/GenericSheets",
    "Correspondence/CoverConvolution",
    "Correspondence/SheetDescent",
)


def compile_relative(research, work, env):
    src = research / ".lake/build/lib/lean/HodgeConjecture"
    dest = Path(work) / "HodgeConjecture"
    dest.mkdir()
    for child in src.iterdir():
        target = dest / child.name
        if child.name in ("Cycles", "Correspondence"):
            target.mkdir()
            for item in child.iterdir():
                if item.is_dir() or item.name.endswith((".olean", ".olean.private", ".olean.server", ".ir")):
                    (target / item.name).symlink_to(item)
        else:
            target.symlink_to(child)
    for name in RELATIVE:
        if (src / f"{name}.olean").exists():
            raise RuntimeError(f"Unexpected duplicate module {name}")
        print(f"Checking {name}", flush=True)
        subprocess.run(
            ["lean", "-o", str(dest / f"{name}.olean"), f"HodgeConjecture/{name}.lean"],
            cwd=HERE.parents[1], env=env, check=True
        )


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
    targets.extend(["HodgeConjecture.Cycles.FiniteGrading",
                    "HodgeConjecture.Cycles.DimensionFunctionRestriction"])
    subprocess.run(["lake", "--no-cache", "build", *targets], cwd=research, check=True)
    path = subprocess.check_output(
        ["lake", "--no-cache", "env", "printenv", "LEAN_PATH"],
        cwd=research, text=True
    ).strip()
    with tempfile.TemporaryDirectory(prefix="rulings-") as work:
        env = dict(os.environ, LEAN_PATH=work + os.pathsep + path)
        compile_relative(research, work, env)
        for module in (*PROOFS, "RulingFamily", "VerifyRulings"):
            print(f"Checking {module}", flush=True)
            subprocess.run(
                ["lean", "-o", str(Path(work) / f"{module}.olean"), f"{module}.lean"],
                cwd=HERE, env=env, check=True
            )


if __name__ == "__main__":
    main()
