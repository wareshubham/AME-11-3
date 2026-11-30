# The antisymmetric contraction of a one-site Schmidt space

For every hypothetical pure AME(11,3), every one-site postselection and every normalized conditional ten-qutrit vector \(v\) from that postselection satisfy
\[
 \frac37\le
 \frac1{252}\sum_{|J|=5}\bigl(243\operatorname{Tr}[(\rho_J^v)^2]-1\bigr)
 \le\frac47.
\]
The Haar mean over the three-dimensional conditional Schmidt space is exactly \(1/2\). This applies in every basis at the conditioned site. The result comes from an exact scalar partial trace of a compressed two-copy operator.

## Antisymmetric contraction

Fix the conditioned site and write the AME vector as \(3^{-1/2}\sum_a|a\rangle V|a\rangle\), where \(V:\mathbb C^3\to(\mathbb C^3)^{\otimes10}\) is an isometry. Put \(\Pi=VV^\dagger\). Let \(F_i\) swap the two copies at physical site \(i\) and define
\[
 T=(V^\dagger\otimes V^\dagger)\prod_{i=1}^{10}\frac{I-F_i}{2}(V\otimes V).
\]
It is positive and supported on the symmetric logical two-copy subspace, because ten local antisymmetric signs multiply to one. Equivalently, using the local Levi-Civita contraction to identify \(\wedge^2\mathbb C^3\) with the dual qutrit, \(T\) is the Gram operator of the resulting bilinear contraction on the conditional space.

For a unit logical vector \(x\), put \(v=Vx\). Expanding the swaps gives
\[
 \langle x|\operatorname{Tr}_2 T|x\rangle
 =2^{-10}\sum_{S\subseteq[10]}(-1)^{|S|}
       \operatorname{Tr}(\rho^v_S\Pi_S),
 \qquad \Pi_S=\operatorname{Tr}_{S^c}\Pi .
\]
This uses the swap identity for the two inputs \(|v\rangle\langle v|\) and \(\Pi\). At \(|S|\le5\), maximal mixing gives \(\Pi_S=3^{1-|S|}I\). At \(|S|\ge6\), set \(t=10-|S|\le4\). In a basis on \(S^c\) one may write
\[
 V|a\rangle=3^{-t/2}\sum_u |u\rangle |f_{a,u}\rangle .
\]
The \(f_{a,u}\) are orthonormal over both labels, since the original marginal on the reference together with \(S^c\) is maximally mixed. Consequently \(\Pi_S\) is \(3^{-t}\) times a projector containing the support of \(\rho^v_S\), so the overlap equals \(3^{-t}\). Thus the partial trace is scalar and evaluates to
\[
 \operatorname{Tr}_2 T
 =2^{-10}\left[
    \sum_{s=0}^5(-1)^s\binom{10}{s}3^{1-s}
    +\sum_{s=6}^{10}(-1)^s\binom{10}{s}3^{s-10}
  \right]I_3
 =\frac{I_3}{6912}.
\]
Positivity gives \(0\le\langle x\otimes x,T(x\otimes x)\rangle\le1/6912\), by bounding this one term with the sum over an orthonormal basis containing \(x\) on the second copy. Its Haar mean is \(\operatorname{Tr}(T)/6=1/13824\), since the average of \(|x\otimes x\rangle\langle x\otimes x|\) is the normalized projector onto the six-dimensional symmetric subspace.

## Conditional five-site purities

Apply the swap expansion instead with both copies equal to \(v\). Each marginal on at most four sites is maximally mixed, from the corresponding marginal including the reference site. Purity matches complementary purities. Hence
\[
 1024\langle x\otimes x,T(x\otimes x)\rangle
 =2\sum_{s=0}^{4}(-1)^s\binom{10}{s}3^{-s}
   -\sum_{|J|=5}\operatorname{Tr}[(\rho_J^v)^2]
 =\frac{44}{27}-\sum_{|J|=5}\operatorname{Tr}[(\rho_J^v)^2].
\]
Substitution gives the claimed interval and mean. The partial-trace constraint fixes the marginal of the antisymmetric Gram operator. The remaining obstruction would require coupling that operator to contractions with other swap patterns or to the corresponding operators for other reference sites.
