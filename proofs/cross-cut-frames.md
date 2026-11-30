# Exact cross-cut Weyl frame equations

The conditional Weyl coefficient equations can be checked without constructing the full block Gram matrices. The equations below hold for every hypothetical AME(11,3). Their linear moment form follows from the copy-factorization constraints already imposed in the [exact three-copy PPT relaxation](three_copy_factorized_sdp.md).

## Frame identities

Fix a reference qutrit \(R\). Write the normalized state as \(\psi=3^{-1/2}\sum_i |i\rangle V|i\rangle\) and set \(P=VV^\dagger=3\rho_{R^c}\). For AME, \(V^\dagger V=I_3\). For a physical Weyl label \(a=(x_a,z_a)\), use \(W_a=X^{x_a}Z^{z_a}\) and \(M_a=V^\dagger W_a V\). Labels supported on a physical set \(S\) form a group \(\mathcal W(S)\) when phases are omitted. The frame \(F_S\) has block columns \(W_a V\) for \(a\in\mathcal W(S)\), and \(G_{S,T}=F_S^\dagger F_T\). The AME constraints give \(M_a=0\) at weights one through four and \(\operatorname{Tr} M_a=0\) at weight five.

The Weyl twirl over \(T\) gives

\[
F_TF_T^\dagger=\sum_{a\in\mathcal W(T)}W_a P W_a^\dagger
=3^{|T|}I_T\otimes\operatorname{Tr}_T P.
\]

Here \(\bar T\) denotes the complement of \(T\) among the physical sites, excluding \(R\). If \(\rho_{\bar T}\) is maximally mixed, then \(F_TF_T^\dagger=\lambda_T I\) with \(\lambda_T=3^{1+|T|-|\bar T|}\). Consequently

\[
G_{S,T}G_{T,U}=\lambda_T G_{S,U}.
\]

This holds for arbitrary physical endpoint sets \(S,U\). In the eleven-qutrit five-cut case \(\lambda_T=3\). From row zero of \(G_{T,T}^2=3G_{T,T}\) we obtain, for every displacement \(h\in\mathcal W(T)\),

\[
\sum_{a+b=h}\omega^{-z_a\cdot x_b}M_aM_b=3M_h.
\]

In particular the identity displacement gives \(\sum_{a\ne0}M_a^\dagger M_a=2I_3\), where only five-site terms survive in the AME case. The total squared Frobenius norm is six. For \(h\ne0\) the identity terms \(a=0\) and \(b=0\) contribute \(2M_h\). After removing them, the remaining convolution of the five-site coefficients is \(M_h\), including zero at weights below five.

## What the three-copy relaxation already enforces

The frame identities extend to an arbitrary pure \(\psi\) with the same definition of \(V\) and any maximally mixed \(\rho_{\bar T}\). The identity

\[
M_a=3\left(\operatorname{Tr}_{R^c}[(I_R\otimes W_a)\rho]\right)^{\mathsf T}
\]

expresses every entry of \(M_a\) linearly in \(\rho\). The \((a,b)\) block of the cross-frame product expands, after the Weyl twirl, to

\[
3^{1+|T|} V^\dagger W_a^\dagger (I_T\otimes\rho_{\bar T})W_b V.
\]

This is a linear contraction of the two-copy marginal containing one entire copy and the sites \(\bar T\) of the second copy. The entrywise identity can therefore be applied directly to a moment operator without assuming a state realization. Its right side follows by replacing that marginal with \(X_1\otimes I_{\bar T}/3^{|\bar T|}\). This is the two-copy instance of the [mixed-copy factorization identity](three_copy_factorization.md). Tracing an unused full copy of the corresponding identity for \(X_3\), and tracing retained sites when \(|\bar T|<5\), gives exactly this instance. The same reasoning with an extra linear test in a third copy uses the original factorization identity. Thus adding these linear frame equations to the current averaged moment system does not exclude its rational PPT witness. The coefficient formulation keeps the Weyl labels and phases available for testing constraints that have additional information.

## Exact control calculation

The [registered checker](../experiments/cross_cut_frames.py) tests the six-qutrit wheel graph and the published eleven-qutrit four-uniform graph with six deficient five-site cuts. It verifies the cut lists by finite-field rank and independently enumerates the short stabilizer labels. For the latter graph, the six deficient cuts have exactly two nonidentity stabilizers on each support. [Dahbi, Appendix 8, equations 56–58](https://arxiv.org/html/2605.05167v3#A8)

With graph adjacency \(A\) on the physical sites and edge vector \(g\) from the reference, the matrix entry \((M_{x,z})_{ij}\) is zero unless \(z=Ax+(i-j)g\). In the nonzero case its value is \(\omega^{-x^\mathsf T A x/2-i g\cdot x}\), obtained by summing the graph character over computational amplitudes. The implementation stores only nonzero coefficients and accumulates products over the integer basis \(1,\omega\). For adjacent frames \(G_{S,T}G_{T,S}\), shifting all three labels by a label supported on \(S\cap T\) preserves block residuals up to a phase. The checker enumerates all nine row representatives for each tested adjacent pair and compares every possibly nonzero block.

| Control | Physical cuts checked | Failed diagonal frame equations by cut | Adjacent pairs tested |
| :--- | ---: | ---: | :--- |
| AME(6,3), wheel center as reference | 10 | 0 | One pair passes |
| Eleven-qutrit graph, reference 1 | 252 | 0 | One pair passes |
| Eleven-qutrit graph, reference 3 | 252 | 4 | One pair passes and one fails |

For reference 1 all deficient five-cuts contain the reference and therefore none is a physical complement. The frame equations pass even though 36 physical cuts contain a nonzero low-weight compression. For reference 3 the four failing diagonal frames have exactly the four deficient complements. The adjacent pair with a deficient middle-frame complement has 27 mismatched blocks across the nine representative rows. The matched pair with a fully mixed middle-frame complement has zero mismatches. These controls establish the checker behavior and locate the constraint in the existing relaxation. They do not settle unrestricted AME(11,3).

    python -S experiments/cross_cut_frames.py experiments/ame-cross-cut.output.json

The [registered parameters](../experiments/ame-cross-cut.manifest.json) and [exact output](../experiments/ame-cross-cut.output.json) record the experiment.
