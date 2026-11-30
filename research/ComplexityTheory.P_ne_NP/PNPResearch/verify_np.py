#!/usr/bin/env python3
"""Rebuild and audit the frozen raw SUBSET-SUM-in-NP supporting result.

Usage:
  python3 PNPResearch/verify_np.py /path/to/formal-conjectures --lean /path/to/lean

Requires Python 3.10+, Git, Lean 4.33.1, and the pinned project's existing Lake
package caches. It downloads nothing and does not alter either checkout. Every
run builds the two upstream modules and all twelve bundle modules into a fresh
private directory. Only prebuilt dependency-package oleans are reused. The two
final declarations are also checked against explicit, unconditional types.

This verifies NP membership, not P = NP, P != NP, or NP-hardness.
"""
from __future__ import annotations

import argparse
import datetime as dt
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

FC_PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_VERSION = "4.33.1"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
UPSTREAM_SHA256 = {
    "FormalConjecturesForMathlib/Computability/BitstringEncoding.lean":
        "2f9fb7cb92e9b7a0fd4f16cec9f7b911d08ae28c155440b980546d10a13b8764",
    "FormalConjecturesForMathlib/Computability/Complexity.lean":
        "aca88dff2908a54d4995ce5a7e65066fca64fb291d834b349c630903ae325bd5",
}
BUILD_ORDER = [
    "SubsetSumCertificates.lean", "PolyTimePrimitives.lean",
    "RawSubsetSumBounds.lean", "RawNatDecoder.lean",
    "RawDelimiterSemantics.lean", "RawDelimiterParser.lean",
    "RawBlocksParser.lean", "RawSubsetSumDecoder.lean",
    "TypedSubsetSumVerifier.lean", "AuditPolyTimePrimitives.lean",
    "AuditTypedSubsetSumVerifier.lean", "SubsetSumNP.lean",
]
MAIN_THEOREMS = [
    "PNPResearch.SubsetSumNP.isPolyTime_verifyMask",
    "PNPResearch.SubsetSumNP.subsetSum_mem_NP",
]
FINAL_TYPE_AUDIT = """import PNPResearch.SubsetSumNP

example : ComplexityTheory.IsPolyTime
    PNPResearch.SubsetSumCertificates.verifyMask :=
  PNPResearch.SubsetSumNP.isPolyTime_verifyMask

example : PNPResearch.SubsetSumCertificates.subsetSum ∈ ComplexityTheory.NP :=
  PNPResearch.SubsetSumNP.subsetSum_mem_NP
"""

# Frozen file identities and the exact audit outputs required from each source.
SOURCE_SPECS = {'AuditPolyTimePrimitives.lean': {'audits': ['PolyTimeSqrtH4Proof.isPolyTime_comp',
                                             'PolyTimeSqrtH4Proof.isPolyTime_pairId',
                                             'PolyTimeSqrtH4Proof.isPolyTime_fst',
                                             'PolyTimeSqrtH4Proof.isPolyTime_dropFirst',
                                             'PolyTimeSqrtH4Proof.isPolyTime_pair',
                                             'PolyTimeSqrtH4Proof.isPolyTime_snd',
                                             'PolyTimeSqrtH4Proof.isPolyTime_const',
                                             'PolyTimeSqrtH4Proof.isPolyTime_select',
                                             'PolyTimeSqrtH4Proof.isPolyTime_ite',
                                             'PolyTimeSqrtH4Proof.isPolyTime_singleton',
                                             'PolyTimeSqrtH4Proof.isPolyTime_append',
                                             'PolyTimeSqrtH4Proof.isPolyTime_foldlCtx',
                                             'PolyTimeSqrtH4Proof.isPolyTime_flatMap',
                                             'PolyTimeSqrtH4Proof.isPolyTime_map',
                                             'PolyTimeSqrtH4Proof.isPolyTime_filter',
                                             'PolyTimeSqrtH4Proof.isPolyTime_distribRight',
                                             'PolyTimeSqrtH4Proof.bitEncode_pair',
                                             'PolyTimeSqrtH4Proof.bitEncode_bool',
                                             'PolyTimeSqrtH4Proof.bitEncode_nil',
                                             'PolyTimeSqrtH4Proof.bitEncode_cons',
                                             'PolyTimeSqrtH4Proof.bitEncode_singleton',
                                             'PolyTimeSqrtH4Proof.bitEncode_append',
                                             'PolyTimeSqrtH4Proof.list_length_le_bitEncode_length',
                                             'PolyTimeSqrtH4Proof.elem_bitEncode_le_list_bitEncode',
                                             'PolyTimeSqrtH4Proof.isPolyTime_addNat',
                                             'PolyTimeSqrtH4Proof.isPolyTime_bitsMSB',
                                             'PolyTimeSqrtH4Proof.isPolyTime_mulNat',
                                             'PolyTimeSqrtH4Proof.isPolyTime_leNat',
                                             'PolyTimeSqrtH4Proof.isPolyTime_listSum',
                                             'PolyTimeSqrtH4Proof.isPolyTime_listLength',
                                             'PolyTimeSqrtH4Proof.bitEncode_nat_eq',
                                             'PolyTimeSqrtH4Proof.encodeNat_length_le_of_lt_two_pow'],
                                  'sha256': '97aa81273e94b16fcd18fd440edc19dcb2571150ac06a53e0e0ae7bb479a4360'},
 'AuditTypedSubsetSumVerifier.lean': {'audits': ['PNPResearch.TypedSubsetSumVerifier.isPolyTime_maskUncons',
                                                 'PNPResearch.TypedSubsetSumVerifier.isPolyTime_scanStep',
                                                 'PNPResearch.TypedSubsetSumVerifier.scan_fold',
                                                 'PNPResearch.TypedSubsetSumVerifier.bitEncode_drop_length_le',
                                                 'PNPResearch.TypedSubsetSumVerifier.isPolyTime_maskedSum',
                                                 'PNPResearch.TypedSubsetSumVerifier.isPolyTime_natEq',
                                                 'PNPResearch.TypedSubsetSumVerifier.isPolyTime_typedVerifier',
                                                 'PNPResearch.TypedSubsetSumVerifier.verifyMask_of_decoded',
                                                 'PNPResearch.TypedSubsetSumVerifier.isPolyTime_typedCore'],
                                      'sha256': '66e634afb9e065f4806cbf9e46022d6aba736053dec8cbc2673fc95f623d9e26'},
 'PolyTimePrimitives.lean': {'audits': [],
                             'sha256': '1e812257637cf364d24899a064ad95d5e0b167bab50645581ea30a3887390e6e'},
 'RawBlocksParser.lean': {'audits': ['PNPResearch.RawBlocksParser.totalUndelimitBlocks_spec',
                                     'PNPResearch.RawBlocksParser.fold_encode_length',
                                     'PNPResearch.RawBlocksParser.isPolyTime_totalUndelimitBlocks'],
                          'sha256': '4769208d83e92495447afa3e55e5e49e7716b545fb65a8aa4e013d0274dfd151'},
 'RawDelimiterParser.lean': {'audits': ['PNPResearch.RawDelimiterParser.isPolyTime_step',
                                        'PNPResearch.RawDelimiterParser.isPolyTime_run',
                                        'PNPResearch.RawDelimiterParser.isPolyTime_totalUndelimit',
                                        'PNPResearch.RawDelimiterParser.isPolyTime_undelimit'],
                             'sha256': '3072477de2b0a466dc54e3b590df72e75e176bfd785d659b72db31b6732a5a52'},
 'RawDelimiterSemantics.lean': {'audits': ['PNPResearch.RawDelimiterParser.totalUndelimit_spec',
                                           'PNPResearch.RawDelimiterParser.fold_encode_length'],
                                'sha256': 'b41365cdda4a5e0903ea719cecdef6596ca94f0090be73b41b4e6ad5c87b2698'},
 'RawNatDecoder.lean': {'audits': ['PNPResearch.RawNatDecoder.isPolyTime_reverse',
                                   'PNPResearch.RawNatDecoder.decodeFold_reverse',
                                   'PNPResearch.RawNatDecoder.decodeFold_encoding_bound',
                                   'PNPResearch.RawNatDecoder.isPolyTime_decodeStep',
                                   'PNPResearch.RawNatDecoder.isPolyTime_decodeFold',
                                   'PNPResearch.RawNatDecoder.isPolyTime_decodeNat'],
                        'sha256': '685366f9d9eab844dc6077976f873b6d76442ae2180cae14bf190559724be607'},
 'RawSubsetSumBounds.lean': {'audits': ['PNPResearch.RawSubsetSumBounds.bitDecode_nat_size_le',
                                        'PNPResearch.RawSubsetSumBounds.bitDecode_nat_size_le_twice',
                                        'PNPResearch.RawSubsetSumBounds.undelimitBlocksAux_budget',
                                        'PNPResearch.RawSubsetSumBounds.bitDecode_natList_budget',
                                        'PNPResearch.RawSubsetSumBounds.decoded_subsetSum_budget',
                                        'PNPResearch.RawSubsetSumBounds.decoded_selectMask_sum_budget',
                                        'PNPResearch.RawSubsetSumBounds.decoded_selectMask_sum_size_add_target_le',
                                        'PNPResearch.RawSubsetSumBounds.bitDecode_natList_encode_length_le_twice',
                                        'PNPResearch.RawSubsetSumBounds.decoded_subsetSum_encode_length_lt_twice'],
                             'sha256': '175f1c591ebd5c2eb25fa423e8c95bd8ef7baf135f4bd70e760fdf6f097092ab'},
 'RawSubsetSumDecoder.lean': {'audits': ['PNPResearch.RawSubsetSumDecoder.decodeNatList_spec',
                                         'PNPResearch.RawSubsetSumDecoder.isPolyTime_decodeNatList',
                                         'PNPResearch.RawSubsetSumDecoder.decodeSubsetInput_spec',
                                         'PNPResearch.RawSubsetSumDecoder.isPolyTime_decodeSubsetInput'],
                              'sha256': '632a29cff787dbee10c6ab20087a08f1b884459181f2ea94469e64da50b23f17'},
 'SubsetSumCertificates.lean': {'audits': ['PNPResearch.SubsetSumCertificates.decoded_subsetSum_length_le',
                                           'PNPResearch.SubsetSumCertificates.sublist_iff_mask',
                                           'PNPResearch.SubsetSumCertificates.subsetSum_iff_mask',
                                           'PNPResearch.SubsetSumCertificates.decoded_subsetSum_iff_bounded_mask',
                                           'PNPResearch.SubsetSumCertificates.nat_size_add_le',
                                           'PNPResearch.SubsetSumCertificates.selectMask_sum_size_le',
                                           'PNPResearch.SubsetSumCertificates.selectMask_sum_encoding_length_le',
                                           'PNPResearch.SubsetSumCertificates.subsetSum_iff_exists_bounded_certificate'],
                                'sha256': '85509857457be034a6289f1179a4bd57c79d424fe03532603ca5999614f1465e'},
 'SubsetSumNP.lean': {'audits': ['PNPResearch.SubsetSumNP.rawVerify_eq_verifyMask',
                                 'PNPResearch.SubsetSumNP.isPolyTime_verifyMask',
                                 'PNPResearch.SubsetSumNP.subsetSum_mem_NP'],
                      'sha256': 'd14b3fa65dbbf1c031ffd5e079aac2e5cc3a67f57139b07e8bf4cd59204d999e'},
 'TypedSubsetSumVerifier.lean': {'audits': [],
                                 'sha256': '5de194f0813cefa42092d2398fe8a7feac3d14632b51a37f5847ee7c1143dbb6'}}

AXIOM_PATTERN = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.S)
NO_AXIOM_PATTERN = re.compile(r"'([^']+)' does not depend on any axioms")
AUDIT_COMMAND_PATTERN = re.compile(r"^#print axioms (\S+)\s*$", re.M)


class VerificationError(RuntimeError):
    pass


def require(condition: bool, message: str) -> None:
    if not condition:
        raise VerificationError(message)


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def utc_now() -> str:
    return dt.datetime.now(dt.timezone.utc).isoformat()


def git_output(checkout: Path, *args: str) -> str:
    result = subprocess.run(
        ["git", "-C", str(checkout), *args], capture_output=True, text=True
    )
    require(result.returncode == 0, "Git check failed: " + result.stderr.strip())
    return result.stdout.strip()


def check_git_source(checkout: Path, relative: str, pin: str) -> None:
    result = subprocess.run(
        ["git", "-C", str(checkout), "show", pin + ":" + relative],
        capture_output=True,
    )
    require(result.returncode == 0, "Cannot read pinned Git source: " + relative)
    require((checkout / relative).read_bytes() == result.stdout,
            "Source differs from pinned Git object: " + relative)


def check_bundle(root: Path) -> dict[str, str]:
    actual = {p.name for p in root.glob("*.lean")}
    require(actual == set(SOURCE_SPECS),
            "The bundle must contain exactly the twelve frozen Lean sources.")
    hashes = {}
    for filename, spec in SOURCE_SPECS.items():
        path = root / filename
        hashes[filename] = digest(path)
        require(hashes[filename] == spec["sha256"],
                "Frozen source hash mismatch: " + filename)
        audits = AUDIT_COMMAND_PATTERN.findall(path.read_text(encoding="utf-8"))
        require(audits == spec["audits"], "Audit directives changed: " + filename)
    require(len(SOURCE_SPECS["AuditPolyTimePrimitives.lean"]["audits"]) == 32,
            "The explicit primitive audit must contain 32 declarations.")
    require(len(SOURCE_SPECS["AuditTypedSubsetSumVerifier.lean"]["audits"]) == 9,
            "The explicit typed-verifier audit must contain 9 declarations.")
    return hashes


def parse_audits(output: str, expected: list[str]) -> dict[str, list[str]]:
    audits = {}
    entries = [(name, [a.strip() for a in raw.split(",") if a.strip()])
               for name, raw in AXIOM_PATTERN.findall(output)]
    entries += [(name, []) for name in NO_AXIOM_PATTERN.findall(output)]
    for name, axioms in entries:
        require(name not in audits, "Duplicate axiom audit output: " + name)
        require(set(axioms) <= ALLOWED_AXIOMS,
                "Unallowed axioms in " + name + ": " + ", ".join(axioms))
        audits[name] = axioms
    require(set(audits) == set(expected),
            "Audit output mismatch; missing=" + str(sorted(set(expected) - set(audits)))
            + "; unexpected=" + str(sorted(set(audits) - set(expected))))
    return audits


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal_conjectures", type=Path,
                        help="Existing checkout at the required FC revision")
    parser.add_argument("--lean", default="lean", help="Lean 4.33.1 executable")
    parser.add_argument("--build-dir", type=Path,
                        help="Private build parent (default: PNPResearch/.verify-build)")
    parser.add_argument("--lock-file", type=Path,
                        help="Optional shared lock for serializing with other Lean jobs")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    fc = args.formal_conjectures.resolve()
    build_parent = (args.build_dir or root / ".verify-build").resolve()
    logs = root / "verification-np"
    logs.mkdir(parents=True, exist_ok=True)
    summary = {
        "schema_version": 1,
        "status": "running",
        "started_utc": utc_now(),
        "formal_conjectures_commit": FC_PIN,
        "mathlib_commit": MATHLIB_PIN,
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "expected_main_theorems": MAIN_THEOREMS,
        "proves_p_versus_np": False,
        "result_scope": "Polynomial-time verification and NP membership of the specified raw binary SUBSET-SUM language",
        "dependency_trust_boundary": "Existing pinned Lake package oleans and the Lean toolchain; both FC modules and every bundle module rebuilt fresh",
        "compiler_flags": ["-j1", "-DwarningAsError=true"],
        "checks": [],
    }
    replacements = [(str(root), "<bundle>"), (str(fc), "<formal-conjectures>")]

    def sanitize(text: str) -> str:
        for old, new in sorted(replacements, key=lambda x: len(x[0]), reverse=True):
            text = text.replace(old, new)
        return text

    def write_summary() -> None:
        target = logs / "summary.json"
        temporary = logs / "summary.json.tmp"
        temporary.write_text(
            json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8"
        )
        temporary.replace(target)

    def compile_source(module: str, source: Path, cwd: Path,
                       expected: list[str], output: Path,
                       source_label: str, env: dict[str, str]) -> None:
        before = digest(source)
        output.parent.mkdir(parents=True, exist_ok=True)
        require(not output.exists(), "Output is not fresh: " + module)
        logfile = logs / (module + ".log")
        command = [lean, "-j1", "-DwarningAsError=true", "-o", str(output),
                   str(source.relative_to(cwd))]
        print("Checking " + module, flush=True)
        started = time.monotonic()
        result = subprocess.run(command, cwd=cwd, env=env, capture_output=True, text=True)
        text = result.stdout + result.stderr
        logfile.write_text(sanitize(text), encoding="utf-8")
        entry = {
            "module": module, "source": source_label, "source_sha256": before,
            "exit_code": result.returncode,
            "duration_seconds": round(time.monotonic() - started, 3),
            "log": str(logfile.relative_to(root)),
            "log_sha256": digest(logfile),
            "expected_audits": expected,
            "source_unchanged": digest(source) == before,
            "status": "failed",
        }
        summary["checks"].append(entry)
        try:
            require(entry["source_unchanged"], "Source changed while compiling: " + source_label)
            require(result.returncode == 0,
                    "Lean failed for " + module + "; see " + entry["log"])
            require(output.is_file(), "Lean did not produce an olean: " + module)
            entry["audits"] = parse_audits(text, expected)
            entry["olean_sha256"] = digest(output)
            entry["status"] = "passed"
        finally:
            write_summary()

    try:
        require(root.name == "PNPResearch", "The package directory must be named PNPResearch.")
        require(set(BUILD_ORDER) == set(SOURCE_SPECS) and len(BUILD_ORDER) == 12,
                "Invalid frozen build order.")
        summary["source_sha256"] = check_bundle(root)
        script_hash = digest(Path(__file__))
        summary["verifier_sha256"] = script_hash
        require(git_output(fc, "rev-parse", "HEAD") == FC_PIN,
                "The formal-conjectures Git revision does not match the required pin.")
        for relative in [*UPSTREAM_SHA256, "lean-toolchain", "lake-manifest.json"]:
            check_git_source(fc, relative, FC_PIN)
        require((fc / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1",
                "The pinned lean-toolchain is not Lean 4.33.1.")
        for relative, expected_hash in UPSTREAM_SHA256.items():
            require(digest(fc / relative) == expected_hash,
                    "Unexpected upstream source hash: " + relative)
        summary["upstream_source_sha256"] = dict(UPSTREAM_SHA256)
        manifest = json.loads((fc / "lake-manifest.json").read_text())
        package_root = fc / manifest["packagesDir"]
        caches = []
        dependencies = []
        for package in manifest["packages"]:
            require(package["type"] == "git", "A dependency is not a pinned Git package.")
            checkout = package_root / package["name"]
            require(git_output(checkout, "rev-parse", "HEAD") == package["rev"],
                    "Dependency Git revision mismatch: " + package["name"])
            if package["name"] == "mathlib":
                require(package["rev"] == MATHLIB_PIN, "Wrong mathlib revision in manifest.")
            cache = checkout / ".lake" / "build" / "lib" / "lean"
            if cache.is_dir():
                caches.append(cache)
            dependencies.append({"package": package["name"], "commit": package["rev"],
                                 "has_lean_cache": cache.is_dir()})
        require(any(p["package"] == "mathlib" and p["has_lean_cache"] for p in dependencies),
                "The existing mathlib Lean cache is required.")
        summary["cached_dependencies"] = dependencies
        lean_found = shutil.which(args.lean)
        require(lean_found is not None, "Lean executable not found.")
        lean = str(Path(lean_found).resolve())
        version_result = subprocess.run([lean, "--version"], cwd=fc,
                                        capture_output=True, text=True)
        version = (version_result.stdout + version_result.stderr).strip()
        require(version_result.returncode == 0 and
                re.search(r"Lean \(version " + re.escape(LEAN_VERSION) + r"(?:,|\))", version),
                "Expected Lean 4.33.1; received: " + version)
        require(LEAN_COMMIT in version, "The Lean release commit does not match.")
        summary["lean_version"] = version
        (logs / "lean-version.log").write_text(version + "\n", encoding="utf-8")
        build_parent.mkdir(parents=True, exist_ok=True)
        build = Path(tempfile.mkdtemp(prefix="run-", dir=build_parent))
        replacements.append((str(build), "<fresh-build>"))
        library = build / "lib" / "lean"
        library.mkdir(parents=True)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [library, *caches])
        env.pop("LEAN_SRC_PATH", None)
        summary["lean_path"] = ["<fresh-build>/lib/lean", *[
            "<formal-conjectures>/" + str(p.relative_to(fc)) for p in caches]]
        summary["fresh_build"] = True
        summary["reuses_formal_conjectures_build_cache"] = False
        summary["reuses_development_private_cache"] = False
        lock_path = (args.lock_file or build_parent / "verification.lock").resolve()
        lock_path.parent.mkdir(parents=True, exist_ok=True)
        print("Waiting for the serial Lean build lock", flush=True)
        with lock_path.open("a+") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            # Recheck all immutable inputs after any wait for the shared lock.
            check_bundle(root)
            for relative, expected_hash in UPSTREAM_SHA256.items():
                require(digest(fc / relative) == expected_hash, "Upstream source changed: " + relative)
                module = relative.removesuffix(".lean").replace("/", ".")
                compile_source(module, fc / relative, fc, [],
                               library / relative.replace(".lean", ".olean"),
                               "<formal-conjectures>/" + relative, env)
            for filename in BUILD_ORDER:
                module = "PNPResearch." + filename.removesuffix(".lean")
                compile_source(module, root / filename, root.parent,
                               SOURCE_SPECS[filename]["audits"],
                               library / "PNPResearch" / filename.replace(".lean", ".olean"),
                               filename, env)
            final_source = build / "FinalTypeAudit.lean"
            final_source.write_text(FINAL_TYPE_AUDIT, encoding="utf-8")
            compile_source("FinalTypeAudit", final_source, build, [],
                           library / "FinalTypeAudit.olean",
                           "<generated explicit final type audit>", env)
            summary["explicit_final_type_checks"] = {
                MAIN_THEOREMS[0]: "ComplexityTheory.IsPolyTime PNPResearch.SubsetSumCertificates.verifyMask",
                MAIN_THEOREMS[1]: "PNPResearch.SubsetSumCertificates.subsetSum ∈ ComplexityTheory.NP",
            }
            require(check_bundle(root) == summary["source_sha256"], "Bundle changed during verification.")
            for relative, expected_hash in UPSTREAM_SHA256.items():
                require(digest(fc / relative) == expected_hash, "Upstream source changed: " + relative)
            require(digest(Path(__file__)) == script_hash, "Verifier changed during verification.")
            require(git_output(fc, "rev-parse", "HEAD") == FC_PIN, "FC Git revision changed.")
            require(git_output(package_root / "mathlib", "rev-parse", "HEAD") == MATHLIB_PIN,
                    "Mathlib Git revision changed.")
        all_audits = {name: axioms for check in summary["checks"]
                      for name, axioms in check.get("audits", {}).items()}
        require(all(name in all_audits for name in MAIN_THEOREMS), "A main theorem audit is missing.")
        summary["main_theorem_axioms"] = {name: all_audits[name] for name in MAIN_THEOREMS}
        summary["audited_declarations"] = len(all_audits)
        summary["bundle_modules_checked"] = len(BUILD_ORDER)
        summary["upstream_modules_checked"] = len(UPSTREAM_SHA256)
        summary["all_sources_unchanged"] = True
        summary["status"] = "passed"
        summary["finished_utc"] = utc_now()
        write_summary()
        print("PASS: 12 bundle modules, 2 fresh upstream modules, "
              + str(len(all_audits)) + " axiom audits, and 2 explicit final type checks.", flush=True)
        return 0
    except (VerificationError, OSError, ValueError, KeyboardInterrupt) as exc:
        summary["status"] = "failed"
        summary["error"] = sanitize(str(exc) or type(exc).__name__)
        summary["finished_utc"] = utc_now()
        write_summary()
        print("FAIL: " + summary["error"], file=sys.stderr, flush=True)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
