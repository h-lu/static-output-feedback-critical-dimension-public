#!/bin/sh
# Run with "sh build.sh" in this source bundle. All writes stay under build/.
set -eu
cd "$(dirname "$0")"
base=$(pwd -P)
out="$base/build"
export TMPDIR="$out/tmp" TEXMFVAR="$out/texmf-var" TEXMFCONFIG="$out/texmf-config"
export XDG_CACHE_HOME="$out/cache" TEXMFOUTPUT="$out"
export SOURCE_DATE_EPOCH=1798344785 FORCE_SOURCE_DATE=1 TZ=UTC LC_ALL=C
mkdir -p "$TMPDIR" "$TEXMFVAR" "$TEXMFCONFIG" "$XDG_CACHE_HOME"
cd manuscript
pdflatex --version > "$out/engine.txt"
for pass in 1 2 3; do
    if ! pdflatex -no-shell-escape -interaction=nonstopmode -file-line-error \
         -halt-on-error -recorder -output-directory="$out" main.tex \
         > "$out/pass-$pass.txt" 2>&1; then
        tail -55 "$out/pass-$pass.txt" >&2
        exit 1
    fi
    cp "$out/main.aux" "$out/pass-$pass.aux"
    cp "$out/main.out" "$out/pass-$pass.out"
done
cmp "$out/pass-2.aux" "$out/pass-3.aux"
cmp "$out/pass-2.out" "$out/pass-3.out"
if grep -Ei 'Overfull|Underfull|undefined (references|citations)|multiply defined|Rerun to get|^!|LaTeX (Warning|Error)|pdfTeX warning' "$out/main.log"; then
    exit 1
fi
cd "$out"
grep -E 'Warning|Output written' main.log || true
sha256sum main.pdf
