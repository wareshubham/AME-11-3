# Three-site swap projection audit

Start at 6887357599ee1b20c8cf87a9ad2f47182dbefbdd. For each of the 180 archived swap cuts, extend the degree-two projection by known triple overlaps containing a fixed site. Audit all eleven choices against the exact archived point. The largest symmetric difference is five. Independently reconstruct a failing raw contraction and replay its uncentered Gram if present. A violation excludes only the fixed assignment.

Seeds 113006 and 113007. One core, one thread, 2 GiB and 290 seconds. No fitting.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 290s prlimit --as=2147483648 python3 -B experiments/joint-three-site-star-audit/run.py /tmp/ame-two-lift-mirrors /tmp/ame-three-site-star.json

Archive exact counts and certificates.

## Verified outcome

The audit tests 1,980 projections across the 180 archived cuts and eleven common-site choices. Of the 29,700 triple overlap occurrences, 27,546 are available in the fixed assignment. The stronger projections fail in 380 cases across 46 cuts. Every original two-site projection passes. One failure uses just the triple of sites $(0,1,9)$ in the cut with ket pair $(0,3)$ for the four-copy center $(4,(0,0,0,0,0,7,7,7,7,9,17))$. The uncentered raw Gram for this example has exact Schur complement $-11635583425770950616612265978031653/27727802173558656000000000000000000000000000000$. All indices are zero based. [Exact counts and certificate](result.json)

Let $H_S$ be the tested overlap for a swap on sites $S$, and let $D$ be the reflection diagonal of the cut. For any audited family of singles, pairs and triples, every two subsets differ at at most five sites. Products of swaps have Gram entries $3^{-|S\triangle T|}$ by the flat marginals. Centering each swap by $1/3$ gives orthogonal vectors with squared norms $(8/9)^{|S|}$. For each chosen triple $T$, its contribution to the projection bound for $D$ is
$$
(9/8)^3\left(H_T-\tfrac13\sum_{\substack{S\subset T\\|S|=2}}H_S
+\tfrac19\sum_{i\in T}H_{\{i\}}-\tfrac1{27}H_{\varnothing}\right)^2.
$$
These terms add to the earlier degree-two bound. A common site ensures that two audited triples cannot have symmetric difference six. The independent replay constructs the original swap networks and eliminates the uncentered Gram directly.

This extends Shub Ware's [two-site projection tests](../six-copy-spectral-moments/README.md) and audits the [joint rational witness](../joint-heldout-positivity-lift/README.md). Varying the moments within the larger model and proving unrestricted AME(11,3) remain open.
