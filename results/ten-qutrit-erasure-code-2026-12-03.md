# Ten-qutrit erasure-encoding search

The code search allows arbitrary complex amplitudes and maintains a three-dimensional isometric logical encoding. The objective uses the 210 five-site cuts containing the reference and the 252 physical five-site cuts. The two groups have separate reported defects. The unchanged evaluator ranks checkpoints by the worst defect across all 462 cuts and then by the mean. [Encoding equations and proofs](../proofs/ten-qutrit-erasure-encoding.md)

| Checkpoint | Worst five-cut defect | Mean five-cut defect |
|---|---:|---:|
| Previous fixed-cut incumbent | 0.24884123161629532 | 0.2229784206534549 |
| Best after the three-start erasure search | 0.22408541128408596 | 0.20736347983694808 |
| Best after joint minimax polishing | 0.19961532273519708 | 0.1978968833107655 |

Independent rescoring of the polished tensor covered all 462 cuts. The worst reference-containing and physical defects were 0.19961532273519708 and 0.1995278223295368, respectively. The encoding isometry residual was \(8.1\times10^{-16}\). Of the mean erasure defect, 0.1894413 came from correlations with the logical reference and 0.0083454 from the erased marginal's own lack of flatness. The final tensor is a numerical checkpoint. Unrestricted existence remains open. [Three-start run](../experiments/unrestricted-erasure-code-2026-12-03/result.json) · [Polishing run](../experiments/unrestricted-erasure-polish-2026-12-03/result.json) · [Checkpoint replay](../experiments/unrestricted-erasure-polish-2026-12-03/verification.json)

The polished checkpoint is kept in the workspace at /workspace/scratch/ame113-erasure-polished.npy. Its SHA-256 is in the replay. The two manifests record inputs, budgets and commands.

## Exact subfamilies

The pure four-erasure equations exclude linear CSS encodings. The normalizer would require a ternary linear code of length ten, dimension at least six and distance at least five. A shortening argument in the proof gives an elementary contradiction. For arbitrary encodings, the code-projector formulation reduces exact AME to the invariant sector conditions \(A_1=\cdots=A_5=0\) and \(A_6=420\). [Proof and scope](../proofs/ten-qutrit-erasure-encoding.md)

Exact graph searches found no pure four-erasure seed in the following labeled families.

| Dahbi-based family | Cases covered |
|---|---:|
| At most two edge changes in the full eleven-site graph | 6,051 graphs and 66,561 reference assignments |
| Fixed ten-site physical graphs, arbitrary reference couplings | 649,539 logical couplings |
| One changed physical edge, arbitrary reference couplings | 58,458,510 logical couplings |
| Two changed physical edges, arbitrary reference couplings | 2,572,174,440 logical couplings |

The last three rows cover 2,631,282,489 labeled logical couplings by exact forbidden-subspace filtering. The independent replay uses parity checks for the full-rank physical crossing matrices. The full eleven-site adjacency screen was independently replayed by batched column elimination. [Full graph shell](../experiments/erasure-code-graph-shell-2026-12-03/verification.json) · [Fixed physical graphs](../experiments/erasure-reference-neighborhood-2026-12-03/verification.json) · [One physical edge](../experiments/erasure-reference-edge-shell-2026-12-03/verification.json) · [Two physical edges](../experiments/erasure-reference-two-physical-edges-2026-12-03/verification.json)
