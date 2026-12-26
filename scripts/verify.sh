#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

checks_only=false
verification_mode=full
if [[ $# -gt 1 ]]; then
  printf 'Usage: bash scripts/verify.sh [--checks-only]\n' >&2
  exit 2
fi
case "${1:-}" in
  '') ;;
  --checks-only) checks_only=true; verification_mode=checks-only ;;
  *) printf 'Usage: bash scripts/verify.sh [--checks-only]\n' >&2; exit 2 ;;
esac

# Keep diagnostics on both success and failure, outside the release by default.
log_dir=${VERIFY_LOG_DIR:-$(mktemp -d "${TMPDIR:-/tmp}/mirup-verify.XXXXXX")}
mkdir -p "$log_dir"
log_dir=$(cd "$log_dir" && pwd)
printf 'Verification logs: %s\n' "$log_dir"
trap 'verification_status=$?; printf "Mode: %s\nExit status: %s\n" "$verification_mode" "$verification_status" > "$log_dir/status.txt"; exit "$verification_status"' EXIT

run_logged() {
  local phase=$1
  shift
  printf '\n== %s ==\n' "$phase"
  "$@" 2>&1 | tee "$log_dir/$phase.log"
}

run_logged 01-manifest sha256sum --check --strict SHA256SUMS
run_logged 02-ceiling-seven-data bash scripts/fetch-data.sh

# Independent checkers. They share no code with the Lean development.
experiments=papers/01-smallest-mirup-counterexamples/experiments
bin=$(mktemp -d "${TMPDIR:-/tmp}/mirup-bin.XXXXXX")
compile() { g++ -O3 -std=c++20 "$experiments/$1" -o "$bin/$2"; }
replay_small_trees() {
  for k in 2 3 4 5 6; do
    python3 "$experiments/comparison-trees/verify.py" "$k"
    "$bin/audit" "$k" "formal/data/ffd$k.json"
  done
}
replay_ceiling_seven() {
  (cd formal/data7 && "$bin/replay" tails.dat && "$bin/audit7")
}
check_two_discard() {
  "$bin/pair" < formal/data/pair.cert
  python3 "$experiments/two-discard/barrier.py"
}
check_profile_boxes() {
  for case in "7 3" "3 5" "3 6"; do
    read -r height mass <<< "$case"
    python3 "$experiments/profile-boxes/verify_boxes.py" "$height" "$mass"
    (cd "$experiments/profile-boxes" && "$bin/boxes" "$height" "$mass")
  done
}
compile comparison-trees/audit.cpp audit
compile comparison-trees/ceiling-seven/replay.cpp replay
compile comparison-trees/ceiling-seven/audit7.cpp audit7
compile two-discard/verify.cpp pair
compile profile-boxes/audit_boxes.cpp boxes
run_logged 03-comparison-trees replay_small_trees
run_logged 04-ceiling-seven replay_ceiling_seven
run_logged 05-two-discard check_two_discard
run_logged 06-profile-boxes check_profile_boxes
run_logged 07-explicit-counterexample python3 "$experiments/explicit-counterexample/verify_gap.py"
if "$checks_only"; then
  printf 'Manifest and independent checkers passed; Lean was not run.\n'
  exit 0
fi

(
  cd formal
  run_logged 08-lean-version lean --version
  run_logged 09-lake-version lake --version
  run_logged 10-mathlib-cache lake exe cache get
  run_logged 11-lean-build lake build
  run_logged 12-axiom-audit lake env lean Audit.lean
)
run_logged 13-audit-comparison python3 scripts/check_axioms.py "$log_dir/12-axiom-audit.log"
# Lake must not silently change the pinned manifest or any other release file.
run_logged 14-manifest-after-build sha256sum --check --strict SHA256SUMS
printf 'Standalone verification passed. Logs: %s\n' "$log_dir"
