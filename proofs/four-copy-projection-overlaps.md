# Hilbert–Schmidt overlaps for copy-invariant paired-swap events

The [projection cap](four-copy-paired-swap-positivity.md#global-copy-symmetry-bound) bounds the probability of a detailed count event by the trace of its compressed projector. A second trace gives sharper upper bounds and exposes exact linear dependencies among the compressed events.

Fix the local irrep word and let its multiplicities be \(c_\lambda\). Work on the tensor product of its \(S_4\) irrep factors. Let \(\Pi\) be the projector onto their common \(S_4\)-invariant subspace, and let \(P_m\) project onto all paired-swap basis words with detailed counts \(m\). Define \(E_m=\Pi P_m\Pi\). The site-averaged four-copy tensor assigns equal weight to all irrep words with those multiplicities. Reordering every word to the chosen word gives the same conditional state, with a positive trace-one density operator \(\omega_c\) on the invariant irrep space. Hence \(q_m=u_c\operatorname{Tr}(\omega_c E_m)\). If \(u_c=0\), every corresponding \(q_m\) is zero.

Write \(b_{\lambda,a}\) for the real integer basis vectors from the paired-swap derivation, with norms squared \(n_{\lambda,a}\). The inner product between two compressed events is
\[
 K_{m,m'}=\operatorname{Tr}(E_mE_{m'})
         =\sum_{\sigma:\operatorname{count}=m}\sum_{\tau:\operatorname{count}=m'}
             |\langle\widehat b_\sigma,\Pi\widehat b_\tau\rangle|^2.
\]
To evaluate it, expand each \(\Pi\) as the average of the 24 common permutations. For fixed \(g,h\in S_4\) and local irrep \(\lambda\), form the polynomial
\[
 \left(\sum_{a,b} u_a v_b
  (b_{\lambda,a}^{\mathsf T}D_\lambda(g)b_{\lambda,b})
  (b_{\lambda,a}^{\mathsf T}D_\lambda(h)b_{\lambda,b})\right)^{c_\lambda}.
\]
Take the coefficient with the two sets of exponents specified by \(m,m'\), multiply the coefficients over the four local irreps, and sum over \(g,h\). Divide by \(24^2\prod_{\lambda,a}n_{\lambda,a}^{m_{\lambda,a}+m'_{\lambda,a}}\). This is exactly the overlap above, since a multinomial coefficient counts the ordered pairs of sign words realizing each local contingency table. All arithmetic can use integers until the final division. The [evaluator](../experiments/four_copy_projection_overlap.py) enumerates contingency tables with the stated margins.

The resulting \(K\) is the Gram matrix of the \(E_m\) in the Hilbert–Schmidt inner product. Every rational vector in its kernel gives an exact homogeneous equality on the corresponding \(q_m\), since zero Hilbert–Schmidt norm forces the same combination of \(E_m\) to vanish.

For an individual event, let \(\tau=\operatorname{Tr}(E_m)\), \(s=K_{m,m}\), and \(r=\operatorname{rank}\Pi\). If \(r>1\), writing \(\lambda\) for the largest eigenvalue and applying Cauchy–Schwarz to the other \(r-1\) eigenvalues gives
\[
 s\ge\lambda^2+\frac{(\tau-\lambda)^2}{r-1},\qquad
 \lambda\le\frac{\tau+\sqrt{(r-1)(rs-\tau^2)}}{r}.
\]
For \(r=1\) the eigenvalue is exactly \(\tau\). The further bounds \(\lambda\le1\) and \(\lambda\le\tau\) follow from \(0\preceq E_m\preceq\Pi\). Rounding the square root upward on a rational grid gives a certified rational coefficient in \(q_m\le u_c\lambda_{\rm upper}\). For a union of events, one can sum the traces and sum the corresponding overlap entries before applying the same bound. These conditions require only the copy symmetry and site averaging and therefore apply to the eleven-qutrit problem.

The [four-qutrit control](../experiments/verify_four_copy_projection_overlap.py) constructs the invariant projectors directly in tensor-product coordinates. All 222 event overlaps agree with the contingency-table formula. The 28 strictly improved caps and the remaining verified caps hold for the exact four-qutrit AME count law.

On the pair-exchange quotient, \(E_{m'}=E_m\) for the exchanged cell \(m'\). The exchange is a common copy permutation and acts as the identity on the invariant space. Thus an orbit of size \(j\) has compressed event \(jE_m\), trace \(j\tau\), and squared trace \(j^2s\). The detailed lift can use the resulting cap directly on the orbit mass. Earlier lift certificates still replay with the bounds they originally used.
