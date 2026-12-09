# A six-copy Gram with erased child squares

On the parent retained blocks (a,5), for 2≤a≤5, use the erased sites i from just the a-site block, including when a=5. Keep Z,W,V,R as in the [collective erasure Gram](collective-erasure-moment-gram.md) with m=a. Put Y_i=E_i X, κ=τ(Y_i²)=1/27 and U_i=Y_i²−κI. The new vector is U=Σ_i U_i.

The unembedded Y_i is one third of the child's scaled partial transpose on (a−1,5). Its square has normalized partial trace I/27 when erasing any of the other sites j of the a-site block, by the [flat traced-square identity](nested-partial-transpose-spectra.md). Thus E_i U_i=U_i and E_j U_i=0 for j≠i in that block. These identities give ⟨U_i,U_j⟩=0 for distinct i and j. They also give ⟨U_i,Y_j⟩=0 for j≠i. Finally ⟨W,U_i⟩=0 by E_i W=0.

Let c_r be the averaged r-th child spectral moment, and v_23 the averaged joint moment E[x²y³] on the smaller-side extension. Every unrestricted AME candidate must have a positive semidefinite Gram of Z,W,V,R,U. The entries added to the previous four-vector matrix are

    G_ZU = G_RU = a(c_3/27 − μκ)
    G_WU = 0
    G_VU = a(v_23/9 − κ t_3)
    G_UU = a(c_4/81 − κ²).

For G_ZU, project X onto E_i before pairing it with U_i. For G_RU, only the summands with matching i survive by the cross-erasure orthogonality. For G_VU use the two-operator trace of X³ and the embedded child square, so this entry uses five copies. For G_UU expand the squared norm of the sum and use the orthogonality of distinct child squares. All coefficients use the same site average, with t_3 the fixed averaged value in V. The matrix is the Schur complement of an affine Gram obtained by including the identity before centering.

## Registered audit

Pin input aef53c4e79d5e962f3014ec72879571c0cb7797b. Use the same keyed matrix witness and flat denominator-24 grid witness from the previous collective erasure audit. Compute all 31 principal minors in each of the four five-vector matrices for each witness. Track which fail when the matching four-vector principal matrix passes and which negative minors contain the new direction. Check the grid mixed and child moments directly from the rational weights. Independently construct the five-operator Gram on an exact five-qubit AME cycle-state control, including explicit normalized erasures and child squares, and compare it to the formula with the local dimension changed to two. No fitting or new random seed. One process and numerical thread, 1 GiB cap and a 120-second wall bound.

From the repository root run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 120s prlimit --as=1073741824 python3 -B experiments/erased-child-square-gram/check.py . /tmp/ame-erased-child-square.json

Archive the script and exact results in experiments/erased-child-square-gram.

## Exact outcome

The replay evaluated all 248 principal minors across the two archived nested witnesses from Shub Ware. At the (2,5,4) cut, each has two negative minors containing U. The first such negative minor uses (Z,V,R,U). The corresponding full five-vector determinant is also negative. Each witness still fails the two previous minors on the same cut. All minors at the other three cut types pass. This tests an additional order-five mixed moment and leaves the joint feasibility question with free moments open. [Exact results](../experiments/erased-child-square-gram/result.json) · [Source witnesses](../experiments/nested-partial-transpose/README.md)

For the control, the script verifies all ten two-qubit marginals of the five-qubit cycle state, then forms the normalized erasures as dense exact matrices. It recovers the added column (1/16, 0, 1/16, 1/16, 1/32) including a strictly positive squared norm for the new vector. The grid replay recomputes the child third and fourth moments, both mixed moments and every parent moment directly from the law and compares them to the cycle-contraction values. [Replay code](../experiments/erased-child-square-gram/check.py)
