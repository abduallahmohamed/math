#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 paths.py
mkdir -p build
for pass in 1 2; do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build ring.tex >build/compiler.txt || { tail -25 build/compiler.txt; exit 1; }
done
cp build/ring.pdf ring.pdf
pdfinfo ring.pdf |grep Pages
grep -E 'Warning|Overfull|Underfull' build/ring.log || true
pdftoppm -scale-to 410 -png ring.pdf build/p
python3 - <<'PY'
from pathlib import Path
from PIL import Image
pages=sorted(Path('build').glob('p-*.png'))
im=Image.new('RGB',(4*326,420*((len(pages)+3)//4)), '#ced9d6')
for i,file in enumerate(pages):
    im.paste(Image.open(file),(326*(i%4),420*(i//4)))
im.save('build/contact.png')
PY
