#!/usr/bin/env bash
# Organizer-side acceptance validation.
#
# Runs, with the pinned toolchain (lean-toolchain, lake-manifest.json), every acceptance check
# and records the results, exact commands, SHA-256 of the trusted inputs and the logs in
# docs/verification/validation/<UTC timestamp>/ (summary: report.md there; the newest report is
# also copied to docs/verification/validation/LATEST.md).  Full logs: logs/validation-<ts>/.
#
# Steps
#   0. pins          lean-toolchain = leanprover/lean4:v4.35.0-rc2, `lean --version`, the
#                    Mathlib rev in lake-manifest.json, the bundled checker binaries (SHA-256)
#   1. hashes        SHA-256 of every trusted input (before; compared again at the end: a trusted
#                    file that changes during validation fails the run)
#   2. gen-check     scripts/gen_challenge.py --check (Challenge.lean = generated copy of Spec)
#   3. headers       scripts/check_module_headers.py --exclude docs (Palomar source rules)
#   4. build         lake build Challenge Solution Validation Chazelle.Hardening.* (with --no-build
#                    only checks that everything is up to date)
#   5. spec-identity lake env lean Checks/SpecIdentity.lean (Challenge ≡ Spec, constant by
#                    constant, second implementation of the comparator's criterion)
#   6. validation    lake env lean Validation.lean (the organizer's exact-type checks; also
#                    elaborated by step 4 — here the VALIDATED lines are captured)
#   7. selftest      negative self-test of the Validation commands (wrong type, defeq-but-not-
#                    syntactically-equal type, wrong module, noncomputable def, custom axiom,
#                    sorry): every case must be rejected
#   8. axioms        scripts/audit_axioms.py --extra-module Validation
#                    --allow Chazelle.linear_time_triangulation@Challenge  (every declaration of
#                    every Chazelle.* module, Solution and Validation; only the Challenge's
#                    deliberate hole may use sorryAx)
#   9. replay        scripts/replay_nanoda.py Validation --theorem <every #require_* name of
#                    Validation.lean>  (leanexport -> nanoda, leanchecker --from-export, con-ron;
#                    with --paranoid also leanchecker-paranoid, lean4lean, con-leche)
#  10. replay-sol    scripts/replay_nanoda.py Solution (the comparator's export of the target)
#  11. fresh         lake env leanchecker --fresh Validation  (replays every constant of the
#                    complete import closure — Lean core, Mathlib, the whole development — into a
#                    fresh environment; ≈ 35 min, ≈ 4.5 GB; skipped with --no-fresh)
#  12. comparator    scripts/run_comparator.sh (only with --comparator; ~1 h)
#
# Nothing in these steps evaluates or unfolds the named constants chazelleC/chazelleK (closed Nat
# terms like 2^(2^30+15)): Validation.lean checks types/bodies syntactically, computability by
# the noncomputable flag, axioms by collectAxioms; the kernels only type-check them.  Do not add
# a step that runs `#eval`/`#reduce`/`decide` on them.
#
# Kernel steps (replays, fresh, comparator) run under `ulimit -v $VMEM_KB` (default 14000000 KB);
# the NDJSON exports are deleted after each replay step.
#
# Options: --no-build --no-fresh --no-replay --paranoid --comparator --jobs N -h|--help
#   --run-id ID    continue the run ID (its logs/ and record directory): the record accumulates
#                  the steps of every invocation with the same ID (latest result per step)
#   --only S1,S2   run only these steps (names as in the table: pins, gen-check, headers, build,
#                  spec-identity, validation, selftest, axioms, replay, replay-paranoid,
#                  replay-sol, replay-sol-paranoid, fresh, comparator).  Used to split a long validation into chunks, e.g.
#                    scripts/validate.sh --paranoid --only pins,gen-check,headers,build,spec-identity,validation,selftest,axioms,replay
#                    scripts/validate.sh --paranoid --run-id <ID> --only replay-paranoid
#                    scripts/validate.sh --paranoid --run-id <ID> --only replay-sol,replay-sol-paranoid
#                    scripts/validate.sh --run-id <ID> --only fresh
#                    scripts/validate.sh --run-id <ID> --comparator --only comparator
# Exit status: 0 only if every executed step passed.
set -uo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
LEAN_BIN=/opt/lean/lean-4.35.0-rc2-linux/bin
export PATH=$LEAN_BIN:$HOME/.elan/bin:$PATH

orig_args="$*"
do_build=1; do_fresh=1; do_replay=1; do_comparator=0; paranoid=""; jobs=2; run_id=""; only=""
while [ $# -gt 0 ]; do
  case "$1" in
    --no-build) do_build=0 ;;
    --no-fresh) do_fresh=0 ;;
    --no-replay) do_replay=0 ;;
    --paranoid) paranoid="--paranoid" ;;
    --comparator) do_comparator=1 ;;
    --jobs) jobs="$2"; shift ;;
    --run-id) run_id="$2"; shift ;;
    --only) only=",$2,"; shift ;;
    -h|--help) sed -n '2,40p' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
    *) echo "error: unknown option $1 (see --help)" >&2; exit 2 ;;
  esac
  shift
done

ts=${run_id:-$(date -u +%Y%m%dT%H%M%SZ)}
logdir="logs/validation-$ts"
recdir="docs/verification/validation/$ts"
mkdir -p "$logdir" "$recdir"
report="$recdir/report.md"

TRUSTED=(lean-toolchain lake-manifest.json lakefile.toml comparator.json
         Chazelle/Spec.lean Challenge.lean Solution.lean Validation.lean
         Checks/SpecIdentity.lean
         scripts/validate.sh scripts/gen_challenge.py scripts/audit_axioms.py
         scripts/replay_nanoda.py scripts/run_comparator.sh scripts/check_module_headers.py
         scripts/check-lean-sources.py)

declare -A result secs
order=()
failed=0
results="$logdir/results.tsv"   # NAME<TAB>RESULT<TAB>SECONDS, appended by every invocation
touch "$results"
echo "$(date -u +%FT%TZ)  scripts/validate.sh $orig_args" >> "$logdir/invocations.txt"
want() { [ -z "$only" ] || [[ "$only" == *",$1,"* ]]; }
record() { printf '%s\t%s\t%s\n' "$1" "$2" "$3" >> "$results"; }

# run_step NAME COMMAND... : log to $logdir/NAME.log, record PASS/FAIL and duration
run_step() {
  local name=$1; shift
  order+=("$name")
  echo "=== [$name] $*"
  echo "\$ $*" > "$logdir/$name.log"
  local t0=$(date +%s)
  "$@" >> "$logdir/$name.log" 2>&1
  local st=$?
  secs[$name]=$(( $(date +%s) - t0 ))
  if [ $st -eq 0 ]; then result[$name]="PASS"; else result[$name]="FAIL (exit $st)"; failed=1; fi
  record "$name" "${result[$name]}" "${secs[$name]}"
  echo "    -> ${result[$name]} (${secs[$name]}s)"
  return $st
}

# limited NAME COMMAND... : like run_step, under `ulimit -v $VMEM_KB` (kernel steps)
VMEM_KB=${VMEM_KB:-14000000}
limited() { local name=$1; shift; run_step "$name" bash -c 'ulimit -v "$0"; exec "$@"' "$VMEM_KB" "$@"; }

# drop the large NDJSON exports written by replay_nanoda.py (hashes are in the replay record)
drop_exports() { rm -f .lake/verification/export-*.ndjson; }

skip_step() { order+=("$1"); result[$1]="skipped ($2)"; secs[$1]=0; record "$1" "skipped ($2)" 0; echo "=== [$1] skipped ($2)"; }

hash_trusted() { sha256sum "${TRUSTED[@]}" 2>&1; }

# ---- 0. pins
pins() {
  local tc; tc=$(tr -d '[:space:]' < lean-toolchain)
  echo "lean-toolchain: $tc"
  [ "$tc" = "leanprover/lean4:v4.35.0-rc2" ] || { echo "unexpected toolchain"; return 1; }
  echo "lean --version: $(lean --version)"
  local p; p=$(lean --print-prefix)
  case $p in "${HOME:-/nonexistent}"/*) p="~${p#"$HOME"}" ;; esac   # home directory as ~
  echo "lean prefix: $p"
  python3 - <<'PY'
import json
m = json.load(open("lake-manifest.json"))
for p in m["packages"]:
    print(f"package {p['name']}: {p['url']} @ {p['rev']}")
ml = [p for p in m["packages"] if p["name"] == "mathlib"][0]
assert ml["rev"] == "065356127b1dc0016f66b7283ce0ce2c4055aa55", ml["rev"]
print("mathlib pin OK (tag v4.35.0-rc2)")
PY
  [ $? = 0 ] || return 1
  for t in lean lake leanexport leanchecker leanchecker-paranoid nanoda_bin con-ron lean4lean con-leche; do
    sha256sum "$LEAN_BIN/$t" || return 1
  done
  strings "$LEAN_BIN/lean4lean" | grep -m1 -E '^4\.[0-9]+\.[0-9]+-nightly' | sed 's/^/lean4lean built against Lean /' || true
}
want pins && run_step pins pins

# ---- 1. hashes (before; kept from the first invocation of a run)
[ -s "$logdir/hashes-before.txt" ] || hash_trusted > "$logdir/hashes-before.txt"

# ---- 2-3
want gen-check && run_step gen-check python3 scripts/gen_challenge.py --check
want headers && run_step headers python3 scripts/check_module_headers.py --exclude docs --quiet

# ---- 4. build (the hardening modules are not all imported by Chazelle.lean; the axiom audit
#      imports every Chazelle/**/*.lean module, so build them too)
hardening=$(find Chazelle/Hardening -name '*.lean' 2>/dev/null | sort | sed 's/\.lean$//; s#/#.#g')
if want build; then
  if [ $do_build = 1 ]; then
    run_step build lake build Challenge Solution Validation $hardening
  else
    run_step build lake build Challenge Solution Validation $hardening --no-build
  fi
fi

# ---- 5. Spec/Challenge identity
want spec-identity && run_step spec-identity lake env lean Checks/SpecIdentity.lean

# ---- 6. organizer checks (captured)
want validation && run_step validation lake env lean Validation.lean

# ---- 7. negative self-test
selftest() {
  local f=".lake/verification/ValidationSelfTest.lean"
  mkdir -p .lake/verification
  cat > "$f" <<'EOF'
module
import Validation
import Solution
-- Every #require_* below must be REJECTED.
#require_theorem Chazelle.linear_time_triangulation : True
#require_theorem Chazelle.linear_time_triangulation : ∃ (prog : Chazelle.Program) (C K : ℕ),
    0 < C ∧ 0 < K ∧ ∀ P : Chazelle.Polygon, P.Simple → ∃ out : List Chazelle.Polygon.Triangle,
      Chazelle.RunsWithin prog P (K * (P.n + 1)) (C * (P.n + 1)) out ∧ P.Triangulates out
#require_theorem Chazelle.linear_time_triangulation : Chazelle.LinearTimeTriangulation from Challenge
#require_def Chazelle.step :
  Chazelle.Program → Chazelle.Polygon → Chazelle.Config → Option Chazelle.Config
public axiom selfTestAx : 1 = 2
public theorem selfTestUsesAx : 1 = 2 := selfTestAx
#require_theorem selfTestUsesAx : 1 = 2
#require_theorem selfTestAx : 1 = 2
public theorem selfTestSorry : 1 = 2 := sorry
#require_theorem selfTestSorry : 1 = 2
-- This one must PASS.
#require_def Chazelle.initConfig : Chazelle.Config from Chazelle.Spec
EOF
  local out; out=$(lake env lean "$f" 2>&1)
  echo "$out"
  local nerr; nerr=$(echo "$out" | grep -c ': error')
  local nok; nok=$(echo "$out" | grep -c '^VALIDATED computable definition Chazelle.initConfig')
  echo "errors: $nerr (expected 7); validated: $nok (expected 1)"
  [ "$nerr" = 7 ] && [ "$nok" = 1 ] \
    && echo "$out" | grep -q "has type" \
    && echo "$out" | grep -q "expected Challenge" \
    && echo "$out" | grep -q "is noncomputable" \
    && echo "$out" | grep -q "forbidden axiom selfTestAx" \
    && echo "$out" | grep -q "forbidden axiom sorryAx"
}
want selftest && run_step selftest selftest

# ---- 8. axiom audit over the full closure
want axioms && run_step axioms python3 scripts/audit_axioms.py --extra-module Validation \
  --allow 'Chazelle.linear_time_triangulation@Challenge' --report "$recdir/axioms.txt"

# ---- 9-10. external kernels
required=$(grep -oE '^#require_(theorem|def) [^ ]+' Validation.lean | awk '{print $2}' | sort -u)
echo "$required" > "$recdir/required-names.txt"
if [ $do_replay = 1 ]; then
  thm_args=()
  for n in $required; do thm_args+=(--theorem "$n"); done
  # the three Palomar kernels and (with --paranoid) the three extra checkers are separate steps,
  # so that each fits in one tracked invocation; each step re-exports
  base_k=nanoda,leanchecker,con-ron; extra_k=leanchecker-paranoid,lean4lean,con-leche
  if want replay; then
    limited replay python3 scripts/replay_nanoda.py Validation "${thm_args[@]}" --jobs "$jobs" --kernels "$base_k"
    drop_exports
  fi
  if want replay-paranoid; then
    if [ -n "$paranoid" ]; then
      limited replay-paranoid python3 scripts/replay_nanoda.py Validation "${thm_args[@]}" --jobs "$jobs" --kernels "$extra_k"
      drop_exports
    else skip_step replay-paranoid "pass --paranoid"; fi
  fi
  if want replay-sol; then
    limited replay-sol python3 scripts/replay_nanoda.py Solution --jobs "$jobs" --kernels "$base_k"
    drop_exports
  fi
  if want replay-sol-paranoid; then
    if [ -n "$paranoid" ]; then
      limited replay-sol-paranoid python3 scripts/replay_nanoda.py Solution --jobs "$jobs" --kernels "$extra_k"
      drop_exports
    else skip_step replay-sol-paranoid "pass --paranoid"; fi
  fi
else
  for st in replay replay-paranoid replay-sol replay-sol-paranoid; do want $st && skip_step $st "--no-replay"; done
fi

# ---- 11. fresh Lean-kernel replay of the whole closure
if want fresh; then
  if [ $do_fresh = 1 ]; then
    limited fresh lake env leanchecker --fresh Validation
  else
    skip_step fresh "--no-fresh"
  fi
fi

# ---- 12. comparator
if want comparator; then
  if [ $do_comparator = 1 ]; then
    limited comparator bash scripts/run_comparator.sh
  else
    skip_step comparator "pass --comparator"
  fi
fi

# ---- hashes (after)
hash_trusted > "$logdir/hashes-after.txt"
if cmp -s "$logdir/hashes-before.txt" "$logdir/hashes-after.txt"; then
  record hashes "unchanged since the first invocation of this run" 0
else
  record hashes "FAIL (a trusted input changed during validation)" 0
fi

# accumulated results of every invocation of this run: latest result per step, first-seen order
mapfile -t steps_seen < <(awk -F'\t' '!seen[$1]++ {print $1}' "$results")
overall=PASS
for st in "${steps_seen[@]}"; do
  r=$(awk -F'\t' -v s="$st" '$1==s {r=$2} END {print r}' "$results")
  t=$(awk -F'\t' -v s="$st" '$1==s {r=$3} END {print r}' "$results")
  result[$st]="$r"; secs[$st]="$t"
  [[ "$r" == FAIL* ]] && overall=FAIL
done
[ $failed = 0 ] || overall=FAIL

# ---- record
{
  echo "# Validation run $ts"
  echo
  echo "Run id: \`$ts\`.  Invocations:"
  echo
  sed 's/^/    /' "$logdir/invocations.txt"
  echo
  echo "git HEAD: \`$(git rev-parse HEAD 2>/dev/null)\`; uncommitted paths: $(git status --porcelain 2>/dev/null | wc -l)  "
  echo "Toolchain: \`$(tr -d '[:space:]' < lean-toolchain)\` — \`$(lean --version)\`  "
  echo "Trusted inputs vs git HEAD: $(git diff --quiet HEAD -- "${TRUSTED[@]}" 2>/dev/null && echo 'identical to HEAD' || echo "MODIFIED: $(git diff --name-only HEAD -- "${TRUSTED[@]}" 2>/dev/null | tr '\n' ' ')")  "
  echo "Overall (every step recorded so far): **$overall**"
  echo
  echo "| step | result | seconds |"
  echo "|---|---|---|"
  for s in "${steps_seen[@]}"; do echo "| $s | ${result[$s]} | ${secs[$s]} |"; done
  echo
  echo "## SHA-256 of the trusted inputs"
  echo
  echo '```'
  cat "$logdir/hashes-before.txt"
  echo '```'
  echo
  echo "## Spec/Challenge identity"
  echo
  echo '```'
  grep -E "identity check" "$logdir/spec-identity.log" 2>/dev/null | cut -c1-400
  echo '```'
  echo
  echo "## Organizer checks (Validation.lean)"
  echo
  echo '```'
  grep -E "^VALIDATED" "$logdir/validation.log" 2>/dev/null | cut -c1-300
  echo '```'
  echo
  echo "## Axiom audit"
  echo
  echo '```'
  grep -E "^(audited|axiom usage|PASS|FAIL|  )" "$logdir/axioms.log" 2>/dev/null | head -20
  echo '```'
  for s in replay replay-paranoid replay-sol replay-sol-paranoid; do
    [ -f "$logdir/$s.log" ] || continue
    echo
    echo "## Kernel replay: $s"
    echo
    echo '```'
    grep -E "nanoda|leanchecker|con-ron|lean4lean|con-leche|axiom|OVERALL|export|SHA|sha256" "$logdir/$s.log" | head -40
    echo '```'
  done
  if [ -f "$logdir/fresh.log" ]; then
    echo; echo "## leanchecker --fresh Validation"; echo; echo '```'; tail -5 "$logdir/fresh.log"; echo '```'
  fi
  if [ -f "$logdir/comparator.log" ]; then
    echo; echo "## lake comparator"; echo; echo '```'; tail -8 "$logdir/comparator.log"; echo '```'
  fi
  echo
  echo "## Pins"
  echo
  echo '```'
  sed 1d "$logdir/pins.log" 2>/dev/null
  echo '```'
  echo
  echo "Full logs: \`$logdir/\` (not committed)."
} > "$report"
for s in pins spec-identity validation selftest; do [ -f "$logdir/$s.log" ] && cp "$logdir/$s.log" "$recdir/$s.log"; done
cp "$logdir/hashes-before.txt" "$recdir/sha256-trusted.txt"
cp "$report" docs/verification/validation/LATEST.md
echo
echo "record: $report"
echo "OVERALL: $([ $failed = 0 ] && echo PASS || echo FAIL)"
exit $failed
