#!/bin/sh
# Three-pass deterministic LaTeX build without shell escape.
set -eu
cd "$(dirname "$0")"
base=$(pwd -P)
out="$base/build"
mkdir -p "$out"
cp "$base"/manuscript/*.tex "$out/"
cd "$out"
export SOURCE_DATE_EPOCH=1798383600 LC_ALL=C TZ=UTC TMPDIR="$out"
for pass in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -recorder main.tex > "run-$pass.log" || { tail -35 "run-$pass.log"; exit 1; }
done
sha256sum main.pdf
