# Two-site centered boundary Gram bound

Let A be the two ket copies of a normalized AME(11,3) tensor and let S_i exchange their boundary wires at site i. For a site set U of size at most two, put W_U = ∏_{i∈U}(S_i−I/3)A. The exchange identity gives ⟨A,S_V A⟩ = Tr(ρ_V²) = 3^{−|V|} for |V|≤5. In an inner product between two W vectors, site factors commute and at most four sites occur. The inner product consequently factors as if the swap signs were independent with mean 1/3. A site belonging to just one set contributes zero. A shared site contributes 8/9. Thus the 67 vectors are pairwise orthogonal with squared norms (8/9)^|U|.

For any complementary array B of the same cut, write d = ∥B∥² and h_U = ⟨B,S_U A⟩. Bessel's inequality gives the following real, site-averaged condition.

    d ≥ h_∅² + (9/8) Σ_i (h_i − h_∅/3)²
        + (81/64) Σ_{i<j} (h_ij − (h_i+h_j)/3 + h_∅/9)².

Averaging the same Gram matrix over site relabelings preserves positivity and taking the real part preserves positivity on real test vectors. The sum can omit any unavailable pair moment. The first two terms recover the published [twelve-vector check](../experiments/joint-single-site-sectors/README.md#joint-check-across-all-eleven-sites-of-the-same-cut). The argument uses four-site purities for all cross terms and covers every pure AME candidate.

## Registered audit

Input revision efc28167c053a481f539c443eae9548e18b60a0f. Test the latest [common PPT and six-copy witness](../experiments/three-copy-positivity-bridge/collective-assignment.json.gz) on all 180 previously sampled ket-pair cuts. Reuse seed 113006 for the original six-copy column order. No new random sample or fit. At each cut use every two-site exchange whose reduced terminal is assigned. Report availability, exact failure counts, minimum slack and first failing case per copy count. Independently reconstruct the first failure through a raw-network swap and an exact Schur calculation. Verify the orthogonality on a small abstract sign control. A negative slack rules out this one assignment. Use one process, one numerical-library thread, a 1 GiB cap and a 240-second wall budget.

From the repository root run:

    PYTHONPATH=handovers/six-copy-contractions OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout -k 5s 240s prlimit --as=1073741824 python3 -B experiments/two-site-centered-boundary/audit.py . /tmp/ame-two-site-boundary.json

Retain the script and result in experiments/two-site-centered-boundary.

## Exact result

Shub Ware's [common PPT and six-copy assignment](https://github.com/wareshubham/AME-11-3/commit/efc28167c053a481f539c443eae9548e18b60a0f) passes the earlier twelve-vector test on all 180 cuts. The audit independently reproduced the published minimum slack in each copy class. Adding the available two-site projections gives the following exact outcomes.

| Copy count | Cuts | Available pair terms | Missing pair terms | Negative slacks |
| --- | ---: | ---: | ---: | ---: |
| 3 | 60 | 3,300 | 0 | 0 |
| 4 | 120 | 5,187 | 1,413 | 20 |

The first failure uses the four-copy word (0,0,0,0,0,7,7,7,7,9,16) and zero-based ket pair (0,2). Its 35 available two-site terms give exact slack

    -308361867288155007716963929765261351403575226055233974846489 / 27977975743726399259108041504998670577664000000000000000000000000000000.

The independent check constructs each matching in raw vertex labels, uses the reverse-order contraction, and eliminates the uncentered 47-vector Gram before comparing the exact slack. The 1,413 missing pair terms were omitted and could only add nonnegative terms to the right side. This excludes the archived assignment. The common moment feasibility problem with these new constraints and free coordinates remains open. [Audit](../experiments/two-site-centered-boundary/audit.py) · [Exact results](../experiments/two-site-centered-boundary/result.json)

## Three-site extension

One can include centered triples as well. Each triple is orthogonal to all vectors of degree at most two, since their union has size at most five. Two distinct triples with overlap are orthogonal for the same reason. For disjoint triples the inner product is 3^(-5) − 3^(-6) = 2/729. In the expansion of the six centered factors, only the term containing all six sites differs from the independent-sign calculation. Its swap expectation is the purity of the complementary five sites. The squared norm of one triple is (8/9)^3 = 512/729.

Thus the centered triple Gram on any subset of available triples is (512 I + 2 C)/729, where C has an edge for each disjoint pair. Each triple has at most binomial(8,3) = 56 neighbors. The Gram is positive definite and its largest eigenvalue is at most 624/729 by the row-sum bound. If r_T denotes the real, averaged overlap with the centered triple W_T, the right side of the two-site inequality can therefore also include (729/624) Σ_T r_T² for any chosen set of triples whose overlaps are determined. For an exact stronger test, use the inverse of their Gram in the Schur complement. The registered audit used terms through degree two.
