# A joint moment Gram across distinct erasures

Take the scaled partial transpose X on retained blocks of sizes (a,5), with 2≤a≤5. Use normalized trace τ, write t_k=τ(X^k) and μ=t_1=3^(-a). Let T be the allowed erased sites from the [flat traced-square identity](nested-partial-transpose-spectra.md). Use the a sites of the smaller block if a<5 and all ten if a=5. Write m=|T| and let E_i be normalized partial trace at i followed by identity embedding.

Consider four Hermitian operators in the normalized Hilbert–Schmidt inner product:

    Z = X − μI
    W = X² − I/3
    V = X³ − t₃I
    R = Σ_{i∈T} (E_i X − μI).

The τ-inner products of Z,W,V give the usual moment Gram with the constant removed. The flat erasure identity gives ⟨W,R⟩=0. Since E_i,E_j are commuting orthogonal projections, ⟨E_i X,E_j X⟩ equals the squared norm of E_i E_j X. For r=1,2 let

    κ_r = 3^(10−n−r−min(n−r,11−n+r)),    n = a+5.

This is the squared norm of X after normalized erasure of any r distinct sites. Indeed the reduced transpose preserves purity, which is fixed by the smaller side of the corresponding cut. Thus ⟨Z,R⟩=m(κ₁−μ²) and ⟨R,R⟩=m(κ₁−μ²)+m(m−1)(κ₂−μ²).

In the joint law notation of the [one-site extension](nested-partial-transpose-spectra.md#neighboring-spectra), take the edge (a−1,5,7−a) to (a,5,6−a) by adding a site to the smaller side. Let v=E[x y³]. On every such parent cut E_i X is the embedded child x divided by three, so the averaged ⟨V,R⟩ is m(v/3−μt₃). When a=5, the other five sites give the same averaged value by exchange of the two five-site sides and full transposition. One may first form the Gram for every labeled parent and then average over the same site relabeling in all entries.

It follows that the following real matrix is positive semidefinite for every unrestricted candidate, with all entries site averaged as above. Write z=m(κ₁−μ²), g=z+m(m−1)(κ₂−μ²), and u=m(v/3−μt₃).

    [ 1/3−μ²       t₃−μ/3     t₄−μt₃     z ]
    [ t₃−μ/3       t₄−1/9     t₅−t₃/3    0 ]
    [ t₄−μt₃       t₅−t₃/3    t₆−t₃²     u ]
    [ z            0         u          g ]

For the averaged formulation, use V=X³−t₃I with t₃ the common averaged moment as a fixed constant when making each labeled Gram. This makes the displayed entries exact even if labeled third moments differ. Alternatively include I as a fifth vector in an affine Gram and take its Schur complement after averaging. The off-diagonal v uses only four copies. The entire test uses at most six copies. It combines orthogonality to multiple erasures, where the overlap of two erased matrices is fixed by a two-site purity.

## Registered audit

Input 2b86ce639c0b5f3b8d001fa714b9cf5f360747f1. Test the four parent sizes on Shub Ware's nested fitted matrix witness and his denominator-24 flat grid witness. For the fitted matrix witness use the published keyed values, which the existing nested replay identifies with the corresponding entries of the full contraction assignment. Reconstruct moments by explicit cycle wiring with the unchanged Schmidt reducer. For the grid witness sum powers of atoms and the mixed law independently from the contraction keys, and compare the two ways of obtaining its input moments. Test all 15 principal minors of each Gram exactly and record the smallest negative example if one exists. Independently cross-check the matrix construction by forming the Gram with individual erasures and scalar I, then applying the sum and centering operations. A negative value rejects only the assignment it evaluates. Use one process and numerical thread, no sampling or seed, a 1 GiB cap and a 120-second wall bound.

From the repository root run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 120s prlimit --as=1073741824 python3 -B experiments/collective-erasure-moment-gram/check.py . /tmp/ame-collective-erasure.json

Save the script and exact report in experiments/collective-erasure-moment-gram.

## Exact outcome

The fitted matrix witness and the denominator-24 flat grid witness each fail two of the 60 principal-minor tests. Both failures occur for the (2,5,4) parent. The negative minors use (Z,V,R) and (Z,W,V,R). For this size z=g=4/81. The independent calculation projects the uncentered Gram with individual erased matrices onto the four listed operators and gives the same entries. It also obtains the grid's input moments directly from its rational atom and cell weights. [Exact rational minors](../experiments/collective-erasure-moment-gram/result.json) · [Replay code](../experiments/collective-erasure-moment-gram/check.py)

An initial control compared the two outgoing arms of the (4,5,2) child. Their parents are (5,5,1) and (4,6,1). The corrected balanced calculation uses the edge to (5,5,1). Its two orientations come from exchanging the labeled sides of the balanced parent, which transposes the matrices in the trace.

The new six-copy condition rules out both published assignments. The joint model with free moments and the unrestricted pure-state question remain open. [Source assignments and scope](../experiments/nested-partial-transpose/README.md)
