# Two-site ternary Golay line extensions cannot support AME(11,3)

Let \(G\) be the ternary \([11,6,5]\) Golay code used in the [short-shift proof](golay-short-shifts.md). No AME(11,3) state can be supported in an affine translate of \(G+\langle a\rangle\) when the short representative \(a\) has weight two. The amplitudes may have arbitrary magnitudes and phases, including zero coefficients. This excludes the remaining collinear three-coset case. Together with the [noncollinear case](golay-short-shifts.md) and the [one-site case](golay-flag.md), it rules out all states whose support is contained in at most three Golay cosets in a product basis.

## Reduction to phased Golay support

Remove the affine shift by coordinate translations. Let \(i,j\) be the two sites in the support of \(a\), and rescale \(a\) in its line to have coordinates \(1,\eta\) there, with \(\eta=1\) or \(2\). Puncture \(G\) at those sites to obtain \(P\subseteq\mathbb F_3^9\). The puncturing is injective, so for \(y\in P\) there is a unique \(g\in G\) projecting to it. Define \(t(y)=g_i\) and \(s(y)=g_j-\eta g_i\). In the candidate support, the pair lies on the basis line \((x,\eta x+s(y))\) with \(x\in\mathbb F_3\). Write its vector at \(y\) in this basis as \(v_y\in\mathbb C^3\).

The [exact character screen](../experiments/golay-pair-screen.output.json) identifies a character of \(P\) by its six values on the punctured generator basis. Physical labels of weight at most five on the nine remaining sites represent all 729 characters. Hence the AME diagonal conditions off the pair make \(\|v_y\|^2=1/729\), by Fourier inversion. Define the rank-one projector \(M(y)=729\,v_yv_y^\dagger\).

For a traceless \(3\times3\) matrix \(B\), use the operator on the pair with block \(\omega^{ks}B\) on the line \((x,\eta x+s)\), for \(k\in\mathbb F_3\). Its expectation multiplied by a phase label of weight at most three off the pair vanishes under the AME assumption. Thus \(y\mapsto\operatorname{Tr}(B M(y))\) has zero Fourier coefficients at every character of the form \(h+ks\), where \(h\) is represented by such a label. The sign convention for the transform is immaterial because the set of tested characters is closed under negation. The screen checks that the missing characters are exactly
\[
\{t+ks,\ -t+ks:k\in\mathbb F_3\}
\]
for each of the 55 pairs and both choices of \(\eta\).

The trace of \(M(y)\) is constant. Its Fourier coefficients consequently consist of \(I_3/3\) at the trivial character and possibly the six missing traceless coefficients. This follows by pairing each other coefficient with all traceless \(B\), as in the one-site proof. Therefore \(M(y)\) depends only on \(s(y),t(y)\). The six missing characters are distinct, so \(s,t\) are independent. At fixed \(s\) the mean over \(t\) of \(M\) is \(I_3/3\), since each nonconstant mode has nonzero \(t\)-component. The three rank-one values indexed by \(t\) are the projections onto an orthonormal basis.

On each of the three pair lines, choose a unitary sending the basis for that line to its computational vectors with first coordinate \(x=t\). Their direct sum is a unitary on the affected pair. It sends the state to a constant-magnitude state on exactly \(G\), with arbitrary phases. Each five-site marginal whose cut keeps the pair on one side remains maximally mixed. This holds by unitary conjugation when both sites are kept and by invariance of partial trace when both are traced out.

## Nonsplitting cuts already contradict the Golay phases

Use the [Golay phase equations](golay_phases.md) in message coordinates \(G\simeq\mathbb F_3^6\). An interacting cut has a weight-five support \(S\), and the code shortenings on \(S\) and its complement have generators \(u,v\), respectively. Orthogonality on the cut requires \(D_uD_v f(x)\in\{1/3,2/3\}\) for each translated mixed difference of the phase \(f:G\to\mathbb R/\mathbb Z\). The same telescoping argument gives the homogeneous constraints \(D_u^2D_v f=D_uD_v^2 f=0\). For the representative pair \(\{1,2\}\), retain the 30 interacting cuts with both sites on the same side. The phase equations use only these cuts.

Let \(A\) be the integer homogeneous constraint matrix for the retained cuts. Diagonalization by additive characters shows its rank is the same in characteristic zero and in every prime characteristic other than three. A character contributes exactly when it is nontrivial on both \(u\) and \(v\) for some retained pair of directions. The exact count gives rank 700. For the registered submatrix of 4,096 actual rows, elimination modulo nine certifies 687 unit invariant factors and 13 invariant factors of valuation one. Their sum is the rational rank of \(A\). The saturation quotient of the submatrix row lattice therefore has three-primary part of exponent three. The row lattice of \(A\) contains the submatrix lattice in the same rational row space, so its saturation quotient is a quotient of that group. The rank equality in other characteristics implies that the quotient for \(A\) has only three-primary torsion.

In Smith coordinates the kernel of \(A\) on \((\mathbb R/\mathbb Z)^{729}\) is generated by its identity component and points of order dividing three, since all nonzero invariant factors are one or three. The mixed-difference map kills the identity component. Its image on the kernel is finite because \(D_uD_v f\) is constant on the \(u\)-lines by the homogeneous equations, and three identical mixed differences telescope to zero. Thus every mixed-difference pattern on the real torus can be represented by an order-three phase, or equivalently an element of \(\ker(A\bmod 3)\) with phase scale \(1/3\).

The [exact image verifier](../experiments/golay_pair_phase_image.py) computes a mod-three kernel basis from the sampled rows, and checks that the basis satisfies every full homogeneous row. Inclusion in both directions then gives the full kernel. The image under all translated mixed differences has dimension 13, larger than the dimension-nine quadratic image. Up to sign there are 90 distinct nonvanishing conditions on its coordinates. The verifier exhausts all \(3^{13}=1{,}594{,}323\) assignments and finds zero vectors nonzero on every condition. The earlier quadratic screen covers only the dimension-nine subspace. An independent scalar C++ enumeration of the reconstructed conditions reproduces the result. [Exact output](../experiments/golay-pair-phase-image.output.json) · [Verification log](../results/experiments.jsonl)

The site permutations \(i\mapsto i+1\) and \(i\mapsto3i\) modulo eleven preserve the enumerated Golay code. They act transitively on unordered site pairs, as the verifier checks by taking the orbit of the representative. Thus the same contradiction applies to all 55 pairs. It only uses cuts that keep the chosen pair on one side, so no property of the discarded split cuts is required.

This also excludes the image of any Golay-supported state under an arbitrary unitary on a single pair of sites. If that image were AME, the original Golay-supported state would satisfy the nonsplitting marginals. Its squared amplitudes are constant by the same diagonal character coverage on the nine sites off the pair. The 30 nonsplitting phase equations then give the contradiction above. The argument allows arbitrary complex input amplitudes, including holes in the Golay support.

## Reproduction and scope

Run the solver-free exact verifier from the repository root with NumPy installed.

    OPENBLAS_NUM_THREADS=1 python -B experiments/golay_pair_phase_image.py \
      experiments/golay-pair-screen.output.json \
      --verify experiments/golay-pair-phase-image.output.json

The [first screen](../experiments/golay-pair-screen.manifest.json) registers the character and quadratic tests. The [second manifest](../experiments/golay-pair-phase-image.manifest.json) registers the full-image verification. The result is scoped to Golay coset supports. Unrestricted AME(11,3) remains open.
