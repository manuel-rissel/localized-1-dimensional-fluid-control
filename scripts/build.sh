#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lean --version
lake --version
python3 scripts/check_sources.py
for target in ScalarForcing Planar.ArcProof.Traces Planar.FixedWall.Control Planar.FixedMean.Control \
    SingleControl.Foundation SingleControl.UniformReturnRule SingleControl.PulseArclength \
    SingleControl.TraceTransport; do
  lake build "$target"
  # Drop transient JSON setup descriptions between stages on small CI runners.
  if [[ "${GITHUB_ACTIONS:-}" == "true" ]]; then
    find .lake/build/ir -type f -name '*.setup.json' -delete
  fi
done
lake build
lake build Challenge
python3 scripts/audit.py
