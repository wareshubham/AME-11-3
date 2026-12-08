# Exact swap-resolved reflection audit

The [registered test](../../proofs/six-copy-swap-resolved-reflection.md) audits two sectors of a local open-wire swap using the [split-cone witness](../six-copy-split-cones/result.json). That witness is indexed by the terminal order established by the repository's [split-cone verifier](../six-copy-split-cones/verify.py). The experiment used input snapshot `cc68a1a7eaca10af88e0dcbe41970b1c63bcba59`, the existing seed 113006, and no optimizer. The independently written second checker replays the first failing example in each sector.

Run from the root of the repository. The first command regenerates the 30,000 rows, recovers the indexed coordinates, and prints all counts. The second rebuilds the networks in the saved diagnostics and checks their reductions and exact determinants.

```sh
PYTHONPATH=handovers/six-copy-contractions OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 \
  timeout -k 5s 240s prlimit --as=1073741824 python3 -uB \
  experiments/six-copy-swap-resolved/audit_swap.py \
  experiments/six-copy-order-bounds/assignment.json.gz \
  experiments/six-copy-split-cones/assignment.json.gz \
  /tmp/ame-swap-resolved-result.json
timeout 20s prlimit --as=1073741824 python3 -B \
  experiments/six-copy-swap-resolved/check_examples.py \
  /tmp/ame-swap-resolved-result.json
diff -u experiments/six-copy-swap-resolved/result.json /tmp/ame-swap-resolved-result.json
```

A candidate enters the sector determinant count only when the four reduced entries are determined. Missing terminal coordinates are counted individually, so one candidate can increment multiple missing-entry counts. Symmetric and antisymmetric failures are counted separately. Absent count fields mean zero.
