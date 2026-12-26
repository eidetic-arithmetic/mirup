#!/usr/bin/env bash
# Decompress the ceiling-7 certificate and check it against the recorded checksums.
set -euo pipefail
cd "$(dirname "$0")/../formal/data7"
for f in prefix.dat tails.dat; do
  [ -f "$f" ] || xz -dkc "$f.xz" > "$f"
done
sha256sum -c ../../scripts/data7.sha256
echo "ceiling-7 data ready"
