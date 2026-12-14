#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
unset PYTHONOPTIMIZE
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
c++ -std=c++17 -O2 experiments/six-copy-reflection/mirrors.cpp -o "$d/m"
c++ -std=c++17 -O2 experiments/six-copy-order-bounds/widths.cpp -o "$d/w"
python3 -B experiments/joint-supported-full-positivity/verify_obstruction.py "$d/w" "$d/out.json"
cmp "$d/out.json" experiments/joint-supported-full-positivity/obstruction.json
python3 -B experiments/joint-fourier-fixed-support-positivity/run.py "$d/m" "$d/w" experiments/joint-fourier-fixed-support-positivity/result.json --verify
python3 -B experiments/six-copy-fractional-mass/replay.py experiments/six-copy-spectral-moments/{spectra,replay}.json "$d/frac.json"
cmp "$d/frac.json" experiments/six-copy-fractional-mass/result.json
