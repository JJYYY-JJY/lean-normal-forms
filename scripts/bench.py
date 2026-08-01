#!/usr/bin/env python3
"""Record the single Kannan--Bachem native benchmark profile."""

from __future__ import annotations

import argparse
import csv
import json
import statistics
import subprocess
import time
from datetime import datetime, timezone
from pathlib import Path

from ValidateArtifact import sha256_file, source_fingerprint


ROOT = Path(__file__).resolve().parent.parent
BINARY = ROOT / ".lake" / "build" / "bin" / "normalforms-kannan-bachem-benchmark"
DEFAULT_PREFIX = (
    ROOT
    / "build"
    / "benchmarks"
    / "research-kannan-bachem-v0.2.0-dev"
)
EXPECTED_CASES = (
    "hnf-prepared-3x3",
    "smith-repeat-2x2",
    "smith-injection-2x2",
)
STAGES = (
    ("prepared_hnf", "hnf", ("hnf-prepared-3x3",)),
    ("smith_repeat", "smith-repeat", ("smith-repeat-2x2",)),
    ("smith_injection", "smith-injection", ("smith-injection-2x2",)),
    ("end_to_end", "all", EXPECTED_CASES),
)
CASE_FIELDS = (
    "case",
    "dimension",
    "input_bits",
    "determinant_bits",
    "input_encoding_bits",
    "arithmetic_operation_total",
    "additions",
    "multiplications",
    "xgcd_calls",
    "normalizations",
    "standalone_divmod_calls",
    "passes",
    "injections",
    "result_bits",
    "left_bits",
    "left_inverse_bits",
    "right_bits",
    "right_inverse_bits",
    "bit_cost",
    "bit_bound",
    "output_encoding_bits",
)


def run(command: list[str]) -> str:
    result = subprocess.run(
        command,
        cwd=ROOT,
        check=False,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    if result.returncode != 0:
        raise RuntimeError(
            f"command failed ({result.returncode}): {' '.join(command)}\n"
            f"{result.stderr}"
        )
    return result.stdout


def parse_scalar(value: str) -> object:
    if value == "true":
        return True
    if value == "false":
        return False
    if "," in value:
        try:
            return [int(part) for part in value.split(",")]
        except ValueError:
            return value
    try:
        return int(value)
    except ValueError:
        return value


def parse_cases(output: str) -> list[dict[str, object]]:
    cases: list[dict[str, object]] = []
    current: dict[str, object] | None = None
    for line in output.splitlines():
        key, separator, raw = line.partition("=")
        if not separator:
            continue
        if key == "case":
            current = {"case": raw}
        elif current is not None:
            current[key] = parse_scalar(raw)
            if key == "valid":
                cases.append(current)
                current = None
    names = tuple(str(case["case"]) for case in cases)
    if not cases or any(case.get("valid") is not True for case in cases):
        raise RuntimeError(f"benchmark returned invalid cases:\n{output}")
    required = set(CASE_FIELDS) - {"output_encoding_bits"}
    for case in cases:
        if not required.issubset(case):
            raise RuntimeError(f"benchmark case lacks metrics: {case}")
        if str(case["case"]).startswith("smith-") and "output_encoding_bits" not in case:
            raise RuntimeError(f"Smith case lacks output encoding length: {case}")
        if int(case["bit_cost"]) > int(case["bit_bound"]):
            raise RuntimeError(f"modeled cost exceeds bound: {case}")
    if any(name not in EXPECTED_CASES for name in names):
        raise RuntimeError(f"unexpected benchmark cases: {names}")
    return cases


def timed_cases(mode: str) -> tuple[float, list[dict[str, object]]]:
    start = time.perf_counter()
    output = run([str(BINARY), mode])
    return time.perf_counter() - start, parse_cases(output)


def write_report(
    prefix: Path,
    fixed_cases: list[dict[str, object]],
    stages: list[dict[str, object]],
    warmups: int,
    measurements: int,
) -> None:
    prefix.parent.mkdir(parents=True, exist_ok=True)
    json_path = Path(f"{prefix}.json")
    csv_path = Path(f"{prefix}.csv")
    checksum_path = Path(f"{prefix}.sha256")
    report = {
        "schema": "normalforms.kannan-bachem-benchmark/v2",
        "profile": "research-kannan-bachem-v0.2.0-dev",
        "research_version": "0.2.0-dev",
        "created_utc": datetime.now(timezone.utc).isoformat(),
        "policy": {
            "warmups": warmups,
            "measurements": measurements,
            "summary_method": "median",
            "hosted_ci_absolute_time_gate": False,
        },
        "cases": fixed_cases,
        "source": source_fingerprint(),
        "binary_sha256": sha256_file(BINARY),
        "stages": stages,
        "trust_boundary": (
            "Native time is observational. Lean's kernel checks correctness, "
            "the concrete encoding bounds, and the arithmetic-leaf trace cost."
        ),
    }
    json_path.write_text(
        json.dumps(report, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    cases_by_name = {str(case["case"]): case for case in fixed_cases}
    with csv_path.open("w", newline="", encoding="utf-8") as stream:
        fields = ("stage", "iteration", "wall_seconds", *CASE_FIELDS)
        writer = csv.DictWriter(stream, fieldnames=fields, lineterminator="\n")
        writer.writeheader()
        for stage in stages:
            for observation in stage["observations"]:
                for case_name in stage["case_names"]:
                    case = cases_by_name[str(case_name)]
                    writer.writerow(
                        {
                            "stage": stage["id"],
                            **observation,
                            **{field: case.get(field, "") for field in CASE_FIELDS},
                        }
                    )
    checksum_path.write_text(
        f"{sha256_file(json_path)}  {json_path.name}\n"
        f"{sha256_file(csv_path)}  {csv_path.name}\n",
        encoding="utf-8",
    )
    print(json_path)
    print(csv_path)
    print(checksum_path)


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Record the Kannan--Bachem benchmark profile."
    )
    parser.add_argument("--warmups", type=int, default=1)
    parser.add_argument("--measurements", type=int, default=7)
    parser.add_argument("--skip-build", action="store_true")
    parser.add_argument("--output-prefix", type=Path, default=DEFAULT_PREFIX)
    arguments = parser.parse_args()
    if arguments.warmups < 0 or arguments.measurements < 1:
        parser.error("warmups must be nonnegative and measurements must be positive")
    if not arguments.skip_build:
        run(["lake", "build", "normalforms-kannan-bachem-benchmark"])
    if not BINARY.is_file():
        raise RuntimeError(f"missing benchmark executable: {BINARY}")

    fixed_cases = parse_cases(run([str(BINARY), "all"]))
    if tuple(str(case["case"]) for case in fixed_cases) != EXPECTED_CASES:
        raise RuntimeError("the fixed benchmark corpus changed")
    stages: list[dict[str, object]] = []
    for stage_id, mode, case_names in STAGES:
        expected = [case for case in fixed_cases if case["case"] in case_names]
        for _ in range(arguments.warmups):
            _, observed = timed_cases(mode)
            if observed != expected:
                raise RuntimeError(f"{stage_id} warmup metrics drifted")
        observations = []
        for iteration in range(1, arguments.measurements + 1):
            wall_seconds, observed = timed_cases(mode)
            if observed != expected:
                raise RuntimeError(f"{stage_id} metrics drifted")
            observations.append(
                {"iteration": iteration, "wall_seconds": round(wall_seconds, 6)}
            )
        wall_times = [float(row["wall_seconds"]) for row in observations]
        stages.append(
            {
                "id": stage_id,
                "case_names": list(case_names),
                "observations": observations,
                "summary": {
                    "wall_seconds": {
                        "minimum": min(wall_times),
                        "median": statistics.median(wall_times),
                        "maximum": max(wall_times),
                    }
                },
            }
        )
    write_report(
        arguments.output_prefix,
        fixed_cases,
        stages,
        arguments.warmups,
        arguments.measurements,
    )
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, RuntimeError, ValueError) as error:
        raise SystemExit(f"kannan-bachem benchmark: {error}") from error
