# Exact linear recovery in the shared-postselection screen

The conditioned retry recovered a rational probability law on **1,514 positive cells**. It satisfies the original paired-swap conditions, all 235 new equality rows, all 30 scalar bounds, and the 90 covariance inequalities used in its solve. The complete covariance test rejects this law in seven of its 33 blocks. Unrestricted AME(11,3) existence remains unresolved. [Certificate](../experiments/four-copy-postselection-scaled-2026-11-30/result.json) · [Derivation](../proofs/four-copy-postselection-positivity.md)

The first solve returned an exact linear law with eight failing covariance blocks. The next solve added rational inequalities from the first law's negative directions and returned the archived law with seven failing blocks. The third numerical solve reached its 85-second setting during crossover and simplex cleanup. It produced no new rational basis. The overall run completed in 204.391 seconds at a peak of 440,512 KiB RSS. [Registration](../experiments/four-copy-postselection-scaled-2026-11-30.manifest.json) · [Compressed solver log](../experiments/four-copy-postselection-scaled-2026-11-30/search.log.gz) · [Resources](../experiments/four-copy-postselection-scaled-2026-11-30/resources.txt)

A separate certificate invocation verified the linear witness. A direct subset replay then checked all 143 signed conditional Fourier equations and confirmed a negative rational quadratic form in every failing covariance block. The failing blocks, labeled by postselection size and subset harmonic degree, are `(3,0)`, `(3,2)`, `(4,0)`, `(4,1)`, `(5,0)`, `(5,1)`, and `(6,0)`. This settles the linear part with the listed cuts. The feasibility of the complete covariance system is open. [Replay result](../experiments/four-copy-postselection-scaled-2026-11-30/verification.txt) · [Direct subset audit](../experiments/four-copy-postselection-scaled-2026-11-30/independent-verification.json)

Replay from the repository root with the registered Python dependencies installed.

    python3 -B experiments/four_copy_postselection.py --verify experiments/four-copy-postselection-scaled-2026-11-30/result.json
