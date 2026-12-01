# Local assignment — balanced partial-transpose moments in the full contraction system

Queue after the joint-profile and Haar-bound assignments. Check all branches for a later claim before launching. The equations at 85d643d require a common cubic trace and positive Hankel and localizing matrices on both types of cut in a 1+5+5 partition. The earlier full contraction replay established linear consistency, but did not determine its intersection with these inequalities. All statements here refer to site-averaged moments. Convexity of the PSD conditions preserves their necessity after averaging.

From the repository root in the checkout containing this handover, run on the local machine with a C++20 compiler and Python 3.10+. Use one process generating rows and one process consuming them, a one-hour wall budget and 6 GiB address-space cap per process. Log the handover commit and output directory before starting. The generator is deterministic.

```bash
set -eu
out=$(mktemp -d /tmp/ame113-balanced-XXXXXXXX)
echo "$out"
git rev-parse HEAD > "$out/manifest.txt"
c++ -std=c++20 -O3 experiments/four_copy_contraction_rows.cpp -o "$out/rows"
export PYTHONPATH="$PWD/experiments:$PWD/handovers/four-copy-contractions"
job=handovers/four-copy-balanced-cuts/project.py
python3 -B "$job" "$out/rows" --support 2 > "$out/control.json"
rc=0
python3 -B handovers/ame113-local/measure.py "$out/resources.txt" timeout -k 15s 3600s prlimit --as=6442450944 python3 -uB "$job" "$out/rows" --support 10 > "$out/projection.json" 2> "$out/search.log" || rc=$?
echo "$rc" > "$out/exit-code.txt"
```

The four protected words are the forward and inverse cycles on the two retained blocks, padded with identity copy labels for cubic traces. The script reduces each word and maps its sorted signature into the C++ key format. Reordering unknowns places those keys last in elimination, so the returned rows give every affine constraint on them from the tested linear system. Column zero means constant one. Multiply each column by its trace factor to obtain the unscaled partial-transpose trace, then multiply by 243^order and divide by the block dimension to obtain its normalized moment.

Independently verify the four raw-word keys with the C++ reducer (instrument a scratch copy to print its key and exponent), count 165,690 backgrounds and rank 49,400. Verify the projected rows by an independent elimination or by checking a reconstructed solution in all original rows. If the supplied rational trial passes, confirm the Hankel and localizing minors on each cut and the shared cubic exactly. It then establishes consistency only of these selected necessary conditions. If the trial fails, solve the projected affine equations together with all principal minors, using real quantifier elimination on the at-most-four retained moments. A failed trial alone excludes only that point. Require an independently checked exact contradiction plus an audit of the moment identities before reporting unrestricted nonexistence. Preserve partial logs on timeout; return compact results to main.
