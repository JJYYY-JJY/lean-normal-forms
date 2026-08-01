#!/usr/bin/env bash
# Copyright (c) 2026 Junye Ji. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.

set -euo pipefail

repo_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd -- "$repo_root"

if [[ "$#" -ne 0 ]]; then
  printf 'usage: scripts/verify.sh\n' >&2
  exit 2
fi

python3 scripts/ValidateArtifact.py
lake build
lake test
lake shake --keep-public NormalForms
lake env lean scripts/AxiomAudit.lean
lake build normalforms-kannan-bachem-benchmark
.lake/build/bin/normalforms-kannan-bachem-benchmark all

if [[ -d .git ]]; then
  git diff --check
fi

printf 'Kannan--Bachem artifact verification passed\n'
