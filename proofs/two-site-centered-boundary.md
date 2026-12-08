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
