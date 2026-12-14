#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=../.lake/paper
mkdir -p "$out"
if [ "$#" -eq 0 ]; then
  set -- layout transverse choices axial reuse pairs speeds
fi
for fig in "$@"; do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$out" "$fig.tex" > "$out/$fig.console" ||
    { tail -30 "$out/$fig.console"; exit 1; }
  cp "$out/$fig.pdf" "$fig.pdf"
  # Keep the dark axes and labels legible on dark Markdown pages.
  pdf2svg "$fig.pdf" "$out/$fig.svg"
  awk '{print} /^<svg / {print "<rect width=\"100%\" height=\"100%\" fill=\"white\"/>"}' \
    "$out/$fig.svg" > "$fig.svg"
  pdftoppm -r 180 -png -singlefile "$fig.pdf" "$out/$fig"
done
