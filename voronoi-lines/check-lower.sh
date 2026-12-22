#!/usr/bin/env bash
# From the project root after "lake exe cache get".
# Usage: bash check-lower.sh [--fresh] [--kinetic] [path-to-local-git-repository]
set -euo pipefail

replay=()
if [[ $# -ge 1 && $1 == --fresh ]]; then
  replay=(--fresh)
  shift
fi
target=Lower
if [[ $# -ge 1 && $1 == --kinetic ]]; then
  target=KineticLower
  shift
fi
if [[ $# -gt 1 ]]; then
  echo "Usage: bash check-lower.sh [--fresh] [--kinetic] [path-to-local-git-repository]" >&2
  exit 2
fi

rev=52335be374ad0e7aaf63ee062c2cef0649a70fad
url=https://github.com/somamaley-ux/superlinear-cubic-envelopes-lean.git
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
repo=${1:-"$work/repo"}
if [[ $# -eq 0 ]]; then
  git init -q "$repo"
  git -C "$repo" fetch --quiet --depth=1 "$url" "$rev"
fi
# Read only the pinned Lean sources. Never run upstream build scripts.
git -C "$repo" archive "$rev" Cubic | tar -x -C "$work"

# v1.0.0 targets Lean 4.36. Make half_pos and half_lt_self available
# in 4.28 by adding one import. All declarations and proofs are unchanged.
sed '/^public import Cubic\.Output$/a\
public import Mathlib.Algebra.Order.Field.Basic
' "$work/Cubic/Transfer.lean" > "$work/Transfer.lean"
mv "$work/Transfer.lean" "$work/Cubic/Transfer.lean"

lake --wfail build Voronoi.Cubics Voronoi.Switches Voronoi.Lower.Inverse
if [[ $target == KineticLower ]]; then
  lake --wfail build Voronoi.Kinetic
fi
LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
export LEAN_PATH

# Import closure of Cubic.lower in dependency order.
for name in Basic Score Config Join Tags Windows Fans Adjacent Winners Counts \
    Base Output Word Recursion Fields Transfer Uniform Pack Ack Lower; do
  echo "Checking Cubic.$name"
  lean -DwarningAsError=true -R "$work" -o "$work/Cubic/$name.olean" "$work/Cubic/$name.lean"
done
lean -DwarningAsError=true -o "$work/Lower.olean" Lower.lean
if [[ $target == KineticLower ]]; then
  lean -DwarningAsError=true -o "$work/KineticLower.olean" KineticLower.lean
fi
leanchecker -v "${replay[@]}" "$target"
