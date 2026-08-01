#!/usr/bin/env python3
"""Validate the single Kannan--Bachem artifact without consulting Git."""

from __future__ import annotations

import csv
import hashlib
import json
import re
from pathlib import Path


ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "artifact" / "source-manifest.txt"
BASELINE = (
    ROOT
    / "benchmarks"
    / "baselines"
    / "research-kannan-bachem-v0.2.0-dev.json"
)
BASELINE_CSV = BASELINE.with_suffix(".csv")
CHECKSUMS = BASELINE.with_suffix(".sha256")
LEAN_ROOTS = (
    "NormalForms.lean",
    "NormalFormsTests.lean",
    "NormalForms/Benchmarks/KannanBachem.lean",
    "scripts/AxiomAudit.lean",
)
FIXED_SOURCE_PATHS = {
    "artifact/Dockerfile",
    "artifact/README.md",
    "artifact/VERSION",
    "lake-manifest.json",
    "lakefile.toml",
    "lean-toolchain",
    "scripts/ValidateArtifact.py",
    "scripts/bench.py",
    "scripts/verify.sh",
}
EXPECTED_CASES = (
    "hnf-prepared-3x3",
    "smith-repeat-2x2",
    "smith-injection-2x2",
)
IMPORT = re.compile(
    r"^\s*(?:(?:public|private|meta)\s+)*import"
    r"(?:\s+(?:all|meta))*\s+([A-Za-z0-9_'.]+)"
)


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def local_lean_import_closure() -> set[str]:
    lean_files = [*ROOT.glob("*.lean"), *ROOT.glob("NormalForms/**/*.lean")]
    modules = {
        path.relative_to(ROOT).with_suffix("").as_posix().replace("/", "."): path
        for path in lean_files
    }
    pending = [ROOT / root for root in LEAN_ROOTS]
    closure: set[Path] = set()
    while pending:
        path = pending.pop()
        if not path.is_file():
            raise ValueError(f"missing Lean source root: {path.relative_to(ROOT)}")
        if path in closure:
            continue
        closure.add(path)
        for line in path.read_text(encoding="utf-8").splitlines():
            match = IMPORT.match(line)
            imported = modules.get(match.group(1)) if match else None
            if imported is not None:
                pending.append(imported)
    return {path.relative_to(ROOT).as_posix() for path in closure}


def manifest_paths(manifest: Path = MANIFEST) -> list[Path]:
    relative_paths = [
        line.strip()
        for line in manifest.read_text(encoding="utf-8").splitlines()
        if line.strip() and not line.lstrip().startswith("#")
    ]
    if relative_paths != sorted(set(relative_paths)):
        raise ValueError("source manifest must contain sorted, unique paths")
    expected = local_lean_import_closure() | FIXED_SOURCE_PATHS
    if set(relative_paths) != expected:
        missing = sorted(expected - set(relative_paths))
        extra = sorted(set(relative_paths) - expected)
        raise ValueError(
            "source manifest differs from the import closure: "
            f"missing={missing}, extra={extra}"
        )
    forbidden = (
        "artifact/source-manifest.txt",
        "benchmarks/baselines/",
        "paper/",
    )
    paths: list[Path] = []
    for relative in relative_paths:
        candidate = Path(relative)
        if (
            candidate.is_absolute()
            or ".." in candidate.parts
            or any(character in relative for character in "*?[")
            or relative == forbidden[0]
            or relative.startswith(forbidden[1:])
        ):
            raise ValueError(f"invalid source-manifest path: {relative}")
        path = ROOT / candidate
        if not path.is_file():
            raise ValueError(f"missing source-manifest file: {relative}")
        paths.append(path)
    if not paths:
        raise ValueError("source manifest is empty")
    return paths


def source_fingerprint(manifest: Path = MANIFEST) -> dict[str, object]:
    paths = manifest_paths(manifest)
    digest = hashlib.sha256()
    for path in paths:
        relative = path.relative_to(ROOT).as_posix().encode("utf-8")
        content = path.read_bytes()
        digest.update(len(relative).to_bytes(8, "big"))
        digest.update(relative)
        digest.update(len(content).to_bytes(8, "big"))
        digest.update(content)
    return {
        "profile_source_file_count": len(paths),
        "profile_source_sha256": digest.hexdigest(),
    }


def validate_cases(report: dict[str, object]) -> None:
    cases = report.get("cases")
    if not isinstance(cases, list):
        raise ValueError("baseline cases must be a list")
    names = tuple(case.get("case") for case in cases if isinstance(case, dict))
    if names != EXPECTED_CASES:
        raise ValueError(f"unexpected benchmark cases: {names}")
    expected_control = {
        "hnf-prepared-3x3": (0, 0),
        "smith-repeat-2x2": (2, 0),
        "smith-injection-2x2": (3, 1),
    }
    for case in cases:
        if not isinstance(case, dict) or case.get("valid") is not True:
            raise ValueError(f"invalid benchmark case: {case}")
        name = str(case["case"])
        if (case.get("passes"), case.get("injections")) != expected_control[name]:
            raise ValueError(f"control trace drifted for {name}")
        if int(case["bit_cost"]) > int(case["bit_bound"]):
            raise ValueError(f"bit cost exceeds its bound for {name}")


def validate_checksums() -> None:
    expected = {
        BASELINE.name: sha256_file(BASELINE),
        BASELINE_CSV.name: sha256_file(BASELINE_CSV),
    }
    observed: dict[str, str] = {}
    for line in CHECKSUMS.read_text(encoding="utf-8").splitlines():
        digest, separator, name = line.partition("  ")
        if not separator:
            raise ValueError(f"invalid checksum line: {line}")
        observed[name] = digest
    if observed != expected:
        raise ValueError("baseline checksum mismatch")


def main() -> int:
    report = json.loads(BASELINE.read_text(encoding="utf-8"))
    if report.get("schema") != "normalforms.kannan-bachem-benchmark/v2":
        raise ValueError("unexpected benchmark schema")
    if report.get("source") != source_fingerprint():
        raise ValueError("baseline source fingerprint does not match the manifest")
    validate_cases(report)
    with BASELINE_CSV.open(newline="", encoding="utf-8") as stream:
        csv_cases = {row["case"] for row in csv.DictReader(stream)}
    if csv_cases != set(EXPECTED_CASES):
        raise ValueError(f"CSV benchmark cases do not match: {csv_cases}")
    validate_checksums()
    print(
        "artifact evidence validated: "
        f"files={report['source']['profile_source_file_count']} "
        f"cases={len(EXPECTED_CASES)}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
