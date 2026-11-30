# Exact full-copy PPT feasibility at the product-overlap cap

The maximizing-product two-copy relaxation has an exact rational witness at \(p=1/729\) satisfying full-copy partial-transpose positivity. The previous witness failed that condition. The new witness satisfies the same original PSD and mixed-copy factorization constraints as the previous one, together with the full new PPT cone. [Original model](product-anchor.md) · [Exact witness](../experiments/product-anchor-ppt-sdp.output.json)

## Exact block model

The original model has 467 coefficient variables, 3,258 affine equations and 389 PSD blocks. The full transpose on the first copy acts site by site. Using the local transpose table already verified on 567 matrix entries, the solver writes each transposed occupation coefficient as a rational linear form in the original variables. For a source occupation count \(c\), the ordered-word multiplicity is \(\binom{11}{c}\). The two double-excitation sectors expand using coefficients \(3/2\) and \(-1/2\) on the trace representation. Dividing each contribution by the target occupation multiplicity gives the target coefficient. The conjugate-first invariant sectors again have one multiplicity-two sector and three scalar sectors. The same unnormalized spin basis gives 543 symbolically nonzero PSD blocks after transposition.

The symbolic transform agrees with the earlier exact witness contraction on all 12,376 occupation patterns. The GHZ control passes both maps. The old endpoint witness reproduces its 34 transposed block failures. Those checks test the modeled transpose against known inputs before optimization.

## Feasibility and scope

Rational elimination leaves 126 free coordinates. Common-kernel reduction decreases the largest nonzero numerical cone to size four. The [registered solve](../experiments/product-anchor-ppt-sdp.manifest.json) reports an approximate solution. Rational recovery then passes the affine equations, all 932 original and transposed blocks before compression, and the variable-anchor inequalities at \(p=1/729\). An independent check contracts the rational vector through the previous partial-transpose checker and verifies exact characteristic polynomial coefficients for all blocks.

Run the solver-free verifier from the repository root.

    python -B -S experiments/product_anchor_ppt_sdp.py \
      experiments/product-anchor-endpoint.output.json \
      --verify experiments/product-anchor-ppt-sdp.output.json

Any relaxation on the full \(p\) interval containing this endpoint with the same constraints is also feasible. The certificate is a positive PPT operator in the relaxation. It establishes neither a separable decomposition into identical pure copies nor an eleven-qutrit AME state.
