# Alternative AME(11,3) routes

## Local projector proof

Conditioning on two of five product-basis outcomes leaves a three-wise
uniform five-qutrit density on three inputs and two extensions.
The radius-one spaces built from the joint predictions require more
dimensions than are available if every prediction succeeds.
The quantitative version gives a loss sum of at least \(11/810\)
for every pair of extensions in the same input basis. Independent
replay checks 28 local overlap corners and the tight four-qutrit
control. At six extensions the separate Hamming-moment bound gives
total loss at least \(2/3\). The proof also gives constraints on the
joint diagonal compressions of local Gram operators from different
six-site marginals. [Proof](../proofs/five-site-prediction-packing.md)

## Elastic separation

The solver completed nine rounds with zero residual on the active
row subset, while the proposals continued to violate original rows.
The smallest recorded maximum original scaled violation was
\(0.4562156509258574\). The tenth round reached its per-solve
75-second limit with 2,432 signed rows active. The full run took
222.027 seconds and 1,174,932 KiB peak RSS. No proposal passed all
linear constraints, and no Farkas certificate was produced.
[Registration](../experiments/four-copy-elastic-2026-12-01.manifest.json)
· [Rounds](../experiments/four-copy-elastic-2026-12-01/result.json)

On the same Linux runtime the endpoint minimum and the three archived
endpoint bases replayed with exactly the same JSON values. The new
quarter-moment report reproduced every previously reported field and
also checked the lower row on all 753 columns. The exact common-law
controls, including corrupted primal and dual data, passed.

## Full-amplitude construction

The first polar run used one Gaussian start and one perturbed graph
start. It formed the nearest matrix with flat left singular values for
each of 12 selected cuts, averaged the corrections, and retained an
update only when the unchanged evaluator improved the score on all
462 cuts. The best maximum defect was \(0.2642745921932252\).
The graph start improved from a maximum defect near 2 while increasing
its mean defect. The Gaussian start improved both its maximum and mean
defects. [Registration](../experiments/unrestricted-polar-2026-12-01.manifest.json)
· [Checkpoints](../experiments/unrestricted-polar-2026-12-01/result.json)

The Linux balanced-profile control also passed. It independently
checked eight balanced Gram entries, 96 mixed entries, two complete
exchange-orbit blocks, the eleven-site rank-one block, and exact
outer fourth-moment substitutions.
[Control output](../experiments/four-copy-elastic-2026-12-01/balanced-profile-replay.log)

## Polar checkpoint continuation and replay

Continuing the best polar checkpoint for 24 further updates reduced
its maximum defect to \(0.25935914518140374\) and its mean defect to
\(0.2487384556388228\). The WSL temporary directory disappeared
before replay. A deterministic rerun in a persistent directory
reproduced the baseline hash and continuation scores. The saved
tensor's hash and both scores then replayed on all 462 cuts.
The earlier fixed-cut incumbent still has the lower maximum
defect, \(0.24884123161629532\). None of the tested tensors qualified
for exact reconstruction.
[Continuation](../experiments/unrestricted-polar-resume-2026-12-01/result.json)
· [Candidate replay](../experiments/unrestricted-polar-resume-2026-12-01/verification.json)
