# Anchored Weyl Grams across overlapping cuts

Let \(\psi\) be a normalized pure AME(11,3) state. For a site \(i\) and a set \(J\) disjoint from \(i\), put
\[
A_{i,J}(X)=3^{|J|}\operatorname{Tr}_i[(X_i\otimes I_J)\rho_{iJ}],
\qquad
G_{i,J}=A_{i,J}^*A_{i,J}\big|_{\mathcal H_i},
\]
where \(\mathcal H_i\) is the eight-dimensional traceless qutrit operator space and both inner products are normalized Hilbert–Schmidt. The adjoint and Gram here refer to the map on \(\mathcal H_i\). For \(|J|=5\), \(G_{i,J}\) is the traceless Gram used in the [shared-qutrit commutator identity](parent-commutator-energy.md), up to input transposition. Define its deficit \(\delta_{i,J}=2-\operatorname{Tr}G_{i,J}^2\).

## An operator-valued support enumerator

For any tensor Weyl \(W\) on \(J\),
\[
\langle W,A_{i,J}(X)\rangle_{\tau_J}
=\langle W\psi,X_i\psi\rangle .
\]
The Gram is therefore a sum of positive rank-one operators, one per Weyl supported in \(J\). Split it into contributions indexed by exact Weyl support. For \(|J|\le4\), the entire Gram vanishes by maximal mixing on \(iJ\). For \(|J|\ge6\), write \(T=J^c\), and choose the Schmidt isometry \(U:\mathbb C^{3^{|T|}}\to\mathbb C^{3^{|J|}}\) from the maximally mixed \(T\) marginal. Then
\[
A_{i,J}(X)=3^{|J|-|T|}U(X_i^{\mathsf T}\otimes I_{T\setminus i})U^\dagger,
\qquad G_{i,J}=3^{2|J|-11}I_{\mathcal H_i}.
\]
For \(|J|=5\), each \(G_{i,J}\) is a positive contraction of trace two. For the trace, adjoining the identity direction to the input gives a map with squared Hilbert–Schmidt norm \(3^6\operatorname{Tr}(\rho_{iJ}^2)=3\). Its identity direction contributes one. For the contraction, it suffices to project onto the orthonormal five-site Weyl frame as below.

For \(S\subseteq i^c\) of size \(k\ge5\), Möbius inversion gives the positive Gram for Weyls of exact support \(S\) as
\[
\left(\sum_{j=6}^{k}(-1)^{k-j}\binom{k}{j}3^{2j-11}\right)I_{\mathcal H_i}
+(-1)^{k-5}\sum_{\substack{J\subseteq S\\|J|=5}}G_{i,J}.
\]
In particular, every six-set \(S\) disjoint from \(i\) satisfies
\[
\sum_{\substack{J\subseteq S\\ |J|=5}}G_{i,J}\preceq3I_{\mathcal H_i}.
\]
Summing over all six-sets outside \(i\) counts every five-set five times, so \(\sum_{|J|=5}G_{i,J}\preceq126I_{\mathcal H_i}\). If \(a\) averages \(\operatorname{Tr}G_{i,J}^2\) and \(b\) averages \(\operatorname{Tr}(G_{i,J}G_{i,L})\) for \(|J\cap L|=4\), the six-set inequality gives \(3\le a+5b\le6\). Indeed a single six-set sum has trace twelve, dimension eight and eigenvalues at most three, so its trace square is between eighteen and thirty-six.

## A Gram with six distinct anchors

Now fix \(J\) of size five. Define \(K_J\) on \(\bigoplus_{i\notin J}\mathcal H_i\), with blocks \(C_{i,j}=A_{i,J}^*A_{j,J}\). The linear map
\[
(X_i)_{i\notin J}\longmapsto\sum_{i\notin J}X_i\psi
\]
is an isometry. Indeed each single-site operator subspace is isometric by one-site maximal mixing, and the subspaces for distinct anchors are orthogonal by two-site maximal mixing and tracelessness. The frame \((W\psi)_W\) for tensor Weyls on \(J\) is orthonormal by five-site maximal mixing. The displayed coefficient identity identifies \(K_J\) with the compression of the projection onto this frame to the six-anchor isometry. Hence \(0\preceq K_J\preceq I\). Taking the \(i\)-th diagonal block of \(K_J-K_J^2\succeq0\) gives
\[
\sum_{\substack{j\notin J\\j\ne i}}C_{i,j}C_{i,j}^*\preceq G_{i,J}-G_{i,J}^2,\qquad
\sum_{\substack{j\notin J\\j\ne i}}\|C_{i,j}\|_{\mathrm{HS}}^2\le\delta_{i,J}.
\]
The norm here is the Hilbert–Schmidt norm of a map between normalized operator spaces. In particular the cross-anchor blocks vanish in row \(i\) whenever its Gram attains the maximum trace square two.

There is also a coherent six-set inequality. For \(|S|=6\) and \(T=S^c\), consider the five anchor sites in \(T\) together. The map \((X_i)_{i\in T}\mapsto\sum_{i\in T}A_{i,S}(X_i)\) is a \(\sqrt3\)-scaled isometry by the Schmidt formula and normalized Hilbert–Schmidt orthogonality of the traceless single-site terms on \(T\). Its orthogonal Weyl-support component for a five-set \(J\subset S\) has Gram \(K_J[T]\), the principal block on those five anchors. This uses that all lower supports are zero, and that the \(J\) component embeds in \(S\) by tensoring with identities, which preserves normalized norm. Different five-sets yield orthogonal output supports, hence
\[
\sum_{\substack{J\subset S\\|J|=5}}K_J[T]\preceq 3I_{40}.
\]
The sum has trace sixty. Its trace square is at most 180, retaining contractions between distinct anchors as well as between distinct cuts.

## Relating two types of parent overlap

For \(i,j\notin J\) distinct, put \(P_i=243\rho_{iJ}\), \(P_j=243\rho_{jJ}\), and lift the projectors to \(ijJ\). In orthonormal traceless Hermitian bases \(X_\alpha\) and \(Y_\beta\), expansion followed by normalized partial trace on \(J\) gives
\[
\mathbb E_J(P_iP_j)-I_{ij}/9
=\frac19\sum_{\alpha,\beta}\langle X_\alpha,C_{i,j}Y_\beta\rangle_{\tau_i}
X_\alpha\otimes Y_\beta .
\]
The terms involving only one traceless basis element vanish because \(A_{i,J}(X_\alpha)\) is traceless. Squaring in normalized Hilbert–Schmidt norm and summing over the other anchors gives
\[
\sum_{\substack{j\notin J\\j\ne i}}\|\mathbb E_J(P_iP_j)-I_{ij}/9\|_{\tau_{ij}}^2
\le\frac{\delta_{i,J}}{81}
=\frac16\|[P_i,\widetilde P_i]\|_{\tau_{\{1,\ldots,11\}}}^2 .
\]
Here \(\widetilde P_i=243\rho_{iK}\) with \(K\) the other five sites outside \(i\). On the right both projectors are lifted to all eleven sites, and the equality uses the exact shared-qutrit commutator identity. A deficit for a pair meeting at one site thus bounds five centered contractions of pairs whose projectors meet in five sites.

## Scope of the constraints

The listed abstract Gram inequalities allow zero deficit. Choose the four orthogonal traceless Cartan planes from the four qutrit Weyl lines. Label the ten sites outside each anchor by the points of \(\mathbb F_2^2\), with multiplicities \(3,3,3,1\). Assign to \(J\) the Cartan-plane projection indexed by the sum of its site labels. A complement has the same sum because the sum over all ten sites is zero. The faces of a fixed six-set have no color more than three times, since the color of a face is the sum on the six-set minus the removed site's label. Setting the abstract cross-anchor blocks to zero also satisfies the six-anchor and five-anchor matrix inequalities. This construction shows that the new Gram constraints alone allow a maximal scalar Fourier energy. Testing the corresponding physical mixed contractions requires retaining additional moment data.

Unrestricted AME(11,3) remains open.
