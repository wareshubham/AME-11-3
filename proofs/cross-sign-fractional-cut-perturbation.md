# A perturbation test for fractional-trace completion cuts

This note tests whether the [archived diagonal law](cross-sign-degree-inequalities.md) admits a different six-site cross-sign completion after its original explicit completion failed a [fractional-trace cut](cross-sign-fractional-trace-cuts.md). It does not rerun the registered free-law solver.

Let \(n_i=\binom6i\), \(q=3^{-10}\), and \(s=q^2/4\). Start with the exact explicit completion. Add an edge \(sI/(n_i n_j)\) for each pair \((i,j)=(1,3),(3,5),(2,4)\), keeping the original edges \(02\) and \(26\). At each endpoint of an added edge, subtract \(sI/[n_i(n_i-1)]\) from its same-layer edge. This preserves all degree equations. Every endpoint of a new edge has \(n_i>1\).

A sufficient set of exact tests for the modified completion is as follows.

- Every same-layer edge is positive and \((n_i-1)X_{ii}\succeq sI\) on repeated layers. Also \(n_i n_j X_{ij}\succeq sI\) on the original edges \(02,26\). The new edges have equality in the latter bound by construction.
- Each centered retained-word label Gram for an individual outside mask remains positive. This can be checked on the layer-indicator matrix and the within-layer differences as in the [retained-word calculation](cross-sign-retained-word-gram.md).
- The mixed outside-mask coefficients of the centered Gram are unchanged, since the changes to the edges are multiples of identity. The [earlier coefficientwise audit](cross-sign-all-nonnegative-mixtures.md) verified these coefficients. Thus the diagonal checks suffice for all nonnegative mixtures.

If these tests pass, all fractional-trace cuts pass, including arbitrary outside indicator mixtures and partial-layer selections. In fact, if a retained selection splits a repeated layer \(i\), it cuts at least \(n_i-1\) edges in that layer. Their total is at least \(s\) on any nonzero indicator by the first test. If the selection is a nonempty proper union of layers, it cuts an edge of the spanning tree of its parity class. That edge contributes at least \(s\). The fractional-trace lower bound is at most \(q^2/4=s\). Empty or full selections have integral trace and give zero on both sides.

## Registered test

Evaluate the modified completion on the same pinned inputs, raw exchange signs and normalization as the [degree replay](cross-sign-degree-inequalities.md#registered-exact-test). Use one process, exact rational arithmetic, no seed, a 120-second wall bound and a 1 GiB address-space limit. Test all matrix floors in the first condition and the centered label Gram for each of the 32 outside mask coordinates across the two parity classes. Verify the degree equations after the perturbation. Record every failed test. Failure of a matrix floor alone does not exclude the modified completion, and a pass does not produce a common resolved four-copy operator.

## Exact result

All ten matrix floors pass by exact fraction-free elimination after clearing positive denominators. All 32 unit outside masks pass the centered Gram and within-layer tests. Each centered layer matrix has zero row sum exactly. The perturbed edges satisfy every degree equation by direct rational substitution. The replay used the same certificate blob a84db1822b548af4e49cb5417734cb6fd70ba7fe as the degree audit.

Therefore the archived diagonal law has a rational cross-sign completion satisfying all fractional-trace cuts on outside indicators, including arbitrary partial-layer selections. It also satisfies the centered Gram and pair caps for all nonnegative outside mixtures by the unchanged mixed coefficients. The earlier completion's failure is repaired at the level of these constraints. The diagonal law itself still fails the [variance equality](paired-swap-variance-row.md#exact-replay-result). A common realization of all the four-copy observables and feasibility for a free diagonal law remain open.
