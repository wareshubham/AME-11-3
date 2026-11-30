# Exact feasibility of the four-copy paired-swap relaxation

The paired-swap count model admits a rational probability law. It uses 1,363 positive cells among 18,651 allowed cells and satisfies all 1,378 equality rows and 3,103 nontrivial projection bounds. The model tests necessary conditions on every hypothetical AME(11,3) state. It leaves unrestricted existence unresolved. [Derivation](../proofs/four-copy-paired-swap-positivity.md) · [Rational basis certificate](../experiments/four-copy-paired-swaps-2026-11-30/result.json)

The equality rows impose the whole eleven-site law of the two independent swap pairs and the degree-five mixed moments of the nine local outcomes. Lower-degree moments follow by counting the number of degree-five extensions of a sampled subset. The projection bounds use the diagonal \(S_4\)-invariant subspace in each fixed irrep pattern. The model does not impose the full antisymmetrizer and marginal-contraction equations on a common moment function. [Full contraction model](../proofs/four-copy-contraction-equations.md)

The exact two-qutrit Bell law passed the control. A separate certificate invocation replayed the saved basis using rational arithmetic. A further check counted subsets directly in each positive cell and matched all 2,002 mixed moments through degree five and all 364 swap shapes, including the zero-probability shapes. It also checked the projection bound for every positive cell using integer arithmetic after clearing the mass denominators. [Verifier](../experiments/four_copy_paired_swaps.py) · [Replay output](../experiments/four-copy-paired-swaps-2026-11-30/verification.txt)

The run used input commit `e6bd07b8bfc023a448ea3900e5e6b084ff84b566` and took 41.039 seconds with a peak RSS of 321,392 KiB. The WSL launch wrapper wrote an empty child exit-code record. The final JSON and the separate replay establish the exact outcome. [Registration](../experiments/four-copy-paired-swaps-2026-11-30.manifest.json) · [Compressed solver log](../experiments/four-copy-paired-swaps-2026-11-30/search.log.gz) · [Resources](../experiments/four-copy-paired-swaps-2026-11-30/resources.txt)

Replay the saved basis from the repository root with the registered Python dependencies installed.

    python3 -B experiments/four_copy_paired_swaps.py --verify experiments/four-copy-paired-swaps-2026-11-30/result.json
