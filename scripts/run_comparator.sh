#!/usr/bin/env bash
# Judge Solution against Challenge the way Palomar does, with the toolchain's own
# `lake comparator`, NanoDa and con-ron.
#
# Adapted from scripts/verify-comparator.sh of PalomarRegistry/PalomarTemplate (template
# commit 2891de4c48955af824969a263d31b25e7a9a1406, Apache-2.0).  Differences:
#   * no `lake exe cache get` (the Mathlib cache host is unreachable here; the project is
#     already built, and `lake comparator` binds the project's own `.lake` writable into its
#     bwrap sandbox, so the existing build is reused and nothing is rebuilt when up to date);
#   * `--from-exports` judges the NDJSON exports written by scripts/replay_nanoda.py
#     (.lake/verification/export-Challenge.ndjson, export-Solution.ndjson) with
#     `--challenge-from-export/--solution-from-export`, which skips the sandboxed build
#     entirely (the exports are produced with the same target list `lake comparator` uses);
#   * `--paranoid` forwards `lake comparator --paranoid` (adds leanchecker-paranoid,
#     lean4lean, con-leche);
#   * `--log FILE` tees the output; `--config FILE` uses another comparator.json.
#
# Usage:
#   scripts/run_comparator.sh                 # sandboxed build + export + judge (what Palomar runs)
#   scripts/run_comparator.sh --from-exports  # judge existing exports, no build
#   scripts/run_comparator.sh --from-exports --paranoid --log docs/verification/comparator.log
#
# Exit codes are `lake comparator`'s: 0 accepted ("Your solution is okay!"), 1 rejected
# (statement mismatch, forbidden axiom, kernel rejection, failed build), 2 could not start.
set -euo pipefail

repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"
export PATH=/opt/lean/lean-4.35.0-rc2-linux/bin:$PATH

from_exports=0
paranoid=""
log=""
config_in="comparator.json"
export_dir=".lake/verification"
while [ $# -gt 0 ]; do
  case "$1" in
    --from-exports) from_exports=1 ;;
    --paranoid) paranoid="--paranoid" ;;
    --log) log="$2"; shift ;;
    --config) config_in="$2"; shift ;;
    --export-dir) export_dir="$2"; shift ;;
    -h|--help) sed -n '2,25p' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
    *) echo "error: unknown option $1 (see --help)" >&2; exit 2 ;;
  esac
  shift
done

for required_command in bwrap lake lean python3; do
  if ! command -v "$required_command" >/dev/null 2>&1; then
    echo "error: $required_command is required to run lake comparator" >&2
    exit 2
  fi
done

toolchain=$(tr -d '[:space:]' < lean-toolchain)
prefix=$(lean --print-prefix)
for tool in lake leanexport leanchecker nanoda_bin con-ron; do
  if [ ! -x "$prefix/bin/$tool" ]; then
    echo "error: toolchain $toolchain does not bundle $tool" >&2
    echo "Palomar requires leanprover/lean4:v4.35.0-rc2 or later" >&2
    exit 2
  fi
done

if [ ! -f lake-manifest.json ]; then
  echo "error: lake-manifest.json is missing; lake comparator resolves dependencies in a sandbox that cannot write it" >&2
  exit 2
fi

# Palomar ignores `enable_nanoda` and rejects `external_kernels` in a submitted comparator.json:
# it registers the toolchain's bundled kernels itself.  This generated copy does the same, so
# the local check judges as the registry does.
config=$(mktemp "${TMPDIR:-/tmp}/palomar-comparator.XXXXXX")
trap 'rm -f "$config"' EXIT
python3 - "$config_in" "$config" "$prefix" <<'PY'
import json
import pathlib
import sys

source, destination, prefix = sys.argv[1:]
try:
    config = json.loads(pathlib.Path(source).read_text(encoding="utf-8"))
except (OSError, UnicodeError, json.JSONDecodeError) as error:
    print(f"error: cannot read valid Comparator config {source}: {error}", file=sys.stderr)
    raise SystemExit(2)
if not isinstance(config, dict):
    print(f"error: {source} must contain one JSON object", file=sys.stderr)
    raise SystemExit(2)
if "external_kernels" in config:
    print(f"error: {source}: external_kernels is not a submitter field; Palomar rejects it", file=sys.stderr)
    raise SystemExit(2)
config.pop("enable_nanoda", None)
config["external_kernels"] = {
    "nanoda": [f"{prefix}/bin/nanoda_bin"],
    "con-ron": [f"{prefix}/bin/con-ron"],
}
pathlib.Path(destination).write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
print("generated comparator config:")
print(json.dumps(config, indent=2))
PY

cmd=(lake comparator --config "$config")
if [ "$from_exports" = 1 ]; then
  for m in Challenge Solution; do
    if [ ! -s "$export_dir/export-$m.ndjson" ]; then
      echo "error: $export_dir/export-$m.ndjson is missing; run: python3 scripts/replay_nanoda.py $m" >&2
      exit 2
    fi
  done
  cmd+=(--challenge-from-export "$export_dir/export-Challenge.ndjson" --solution-from-export "$export_dir/export-Solution.ndjson")
  echo "judging exports: $(sha256sum "$export_dir/export-Challenge.ndjson" "$export_dir/export-Solution.ndjson" | tr '\n' ' ')"
fi
if [ -n "$paranoid" ]; then cmd+=("$paranoid"); fi

echo "running: ${cmd[*]}"
start=$(date +%s)
set +e
if [ -n "$log" ]; then
  mkdir -p "$(dirname "$log")"
  "${cmd[@]}" 2>&1 | tee "$log"
  status=${PIPESTATUS[0]}
else
  "${cmd[@]}"
  status=$?
fi
set -e
echo "lake comparator exit code: $status ($(( $(date +%s) - start ))s)"
exit "$status"
