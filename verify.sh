#!/usr/bin/env bash
set -euo pipefail

lake build --wfail
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run Export.lean > .lake/proofs.ndjson
lake env leanchecker --from-export .lake/proofs.ndjson
lake env nanoda_bin nanoda.json < .lake/proofs.ndjson
