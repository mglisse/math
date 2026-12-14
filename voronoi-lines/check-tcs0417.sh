#!/usr/bin/env bash
# Run from voronoi-lines after `lake exe cache get`.
# Optional argument: a local TCS500 Git repository containing the pinned commit.
set -euo pipefail

rev=b8c7c680650176a0e5b4a613c7f16a5b1df24065
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
repo=${1:-"$work/TCS500"}
if [[ $# -eq 0 ]]; then
  git init -q "$repo"
  git -C "$repo" fetch --quiet --depth=1 https://github.com/vaclavrozhon/TCS500.git "$rev"
fi
git -C "$repo" archive "$rev" Atlas500/GroupB | tar -x -C "$work"

lake --wfail build Voronoi.Lines
mkdir -p "$work/out/GroupB"
LEAN_PATH="$work/out:$(lake env printenv LEAN_PATH)"
export LEAN_PATH

# Build only the import closure of the benchmark module, in dependency order.
for name in Models Optimization Geometry ArithmeticMachine RealPrograms \
    Combinatorics Circuits Oracles Numerical Learning Statistical ArithmeticCircuits \
    Gaussian Continuous; do
  lean -R "$work/Atlas500" -o "$work/out/GroupB/$name.olean" \
    "$work/Atlas500/GroupB/$name.lean"
done
lean -DwarningAsError=true -o "$work/out/TCS0417.olean" TCS0417.lean
leanchecker -v TCS0417
