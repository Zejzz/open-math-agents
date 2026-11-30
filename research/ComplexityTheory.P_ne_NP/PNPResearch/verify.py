#!/usr/bin/env python3
"""Recheck this research bundle against its pinned Lean dependencies."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time


FC_REV = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FILES = (
    "GeneralComposition.lean",
    "SubsetSumCertificates.lean",
    "BooleanArithmeticBarrier.lean",
)


def git_revision(directory):
    return subprocess.check_output(
        ["git", "-C", str(directory), "rev-parse", "HEAD"], text=True
    ).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal_conjectures", type=Path)
    parser.add_argument("--lean", default=shutil.which("lean"))
    args = parser.parse_args()
    if not args.lean:
        parser.error("Provide --lean /path/to/Lean-4.33.1/bin/lean")

    root = Path(__file__).resolve().parent
    fc = args.formal_conjectures.resolve()
    mathlib = fc / ".lake/packages/mathlib"
    if git_revision(fc) != FC_REV:
        parser.error("formal-conjectures is not at the pinned commit " + FC_REV)
    if git_revision(mathlib) != MATHLIB_REV:
        parser.error("mathlib is not at the pinned commit " + MATHLIB_REV)

    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    if "version 4.33.1," not in version:
        parser.error("Expected Lean 4.33.1, received " + version)

    paths = [fc / ".lake/build/lib/lean"]
    paths.extend(sorted((fc / ".lake/packages").glob("*/.lake/build/lib/lean")))
    paths = [str(path) for path in paths if path.is_dir()]
    if not paths:
        parser.error("No compiled dependencies found; obtain the pinned Lake caches first")
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(paths)
    reports = root / "verification"
    reports.mkdir(exist_ok=True)
    summary = {
        "lean": version,
        "formal_conjectures_commit": FC_REV,
        "mathlib_commit": MATHLIB_REV,
        "proves_p_versus_np": False,
        "results": [],
    }

    for name in FILES:
        source = root / name
        digest = hashlib.sha256(source.read_bytes()).hexdigest()
        start = time.monotonic()
        process = subprocess.run(
            [args.lean, "-j2", "-DwarningAsError=true", str(source)],
            cwd=fc, env=env, capture_output=True, text=True, timeout=600,
        )
        output = process.stdout + process.stderr
        (reports / (source.stem + ".log")).write_text(output)
        audits = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
        unexpected = sorted({
            axiom.strip()
            for _, axioms in audits
            for axiom in axioms.split(",")
            if axiom.strip() and axiom.strip() not in ALLOWED_AXIOMS
        })
        unchanged = digest == hashlib.sha256(source.read_bytes()).hexdigest()
        accepted = process.returncode == 0 and bool(audits) and not unexpected and unchanged
        result = {
            "file": name,
            "sha256": digest,
            "exit_code": process.returncode,
            "axiom_audits": [
                {"theorem": theorem, "axioms": [a.strip() for a in axioms.split(",") if a.strip()]}
                for theorem, axioms in audits
            ],
            "unexpected_axioms": unexpected,
            "source_unchanged_during_check": unchanged,
            "elapsed_seconds": round(time.monotonic() - start, 3),
            "passed": accepted,
        }
        summary["results"].append(result)
        print(("PASS" if accepted else "FAIL") + " " + name, flush=True)
        if not accepted:
            print(output, flush=True)

    summary["all_passed"] = all(item["passed"] for item in summary["results"])
    (reports / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    return 0 if summary["all_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
