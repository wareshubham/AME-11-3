# Three conditional branches and a feasible grouped relaxation

Across any chosen one-site flag an AME vector has the form sum_i |i>u_i/sqrt(3)
with orthonormal ten-qutrit branches. Conversely such a vector is AME exactly
when all four-site reductions of |u_i><u_j| are delta_ij I/81, and all
five-site reductions of the average of |u_i><u_i| are I/243. These are the
210 cuts containing the flag and 252 cuts excluding it, by direct partial
trace. In particular both partner branches lie in the orthogonal complement
of the span of all weight-at-most-four Pauli translates of each branch.

## What the experiment tests

For a fixed exact Pauli support let M_ij(P)=<u_i|P|u_j>. Use its nine-index-pair
Gram matrix G_ij,kl=sum_P M_ij(P) conjugate(M_kl(P)), summing Paulis without
phases on that exact support. Average over permutations of the ten sites
so the moment depends only on weight w. All nine branch-pair indices are
retained. Seek a positive Gram at each weight with rank at most 8^w.
At weight zero the Pauli is identity; weights one through four must vanish.
At weight five the squared norm of the branch trace must vanish.

In addition set H_s=3^(-s) sum_w binom(s,w) G_w for w from zero to s.
Pauli orthogonality identifies each entry with a trace of two branch
reductions. Contracting the same four vectors in the opposite order gives
H_s[ij,kl]=H_(10-s)[lj,ki]. These are necessary identities even for
distinct branches. Site averaging preserves the identity; a rank bound
need not in general survive averaging, but the exhibited witness satisfies
even the single-support rank bound.

## Rational witness

Take G_w[ij,kl]=a_w delta_ij delta_kl + b_w delta_ik delta_jl.
The pairs in weight order are
(1,0), four copies of (0,0), (-1/4,3/4), (1/2,9/2), (3/4,135/4),
(-7,291), (49/2,4509/2), (-63,18225).
The scalar and traceless eigenvalues are 3a+b and b. At weight five
the trace sector vanishes, while the diagonal variance per branch is
1/2 and its covariance with either partner is -1/4.

To derive the witness, take the formal squared Pauli sums e_w per exact
support from the eleven-site pure marginal purities by binomial inversion.
The identity flag coefficient gives e_w=a+b/3 from tr(M)/3; summing the
eight traceless flag Paulis gives e_(w+1)=8b/3 by Pauli orthogonality.
The checker validates the resulting table directly, including all 891
ordered complementary contraction identities.

This solves a relaxation only. It loses labels of equal-weight subsets
and of the individual Paulis on a subset. Most importantly it omits
factorization through the same three vectors across all supports.
Consequently it cannot certify a two-dimensional orthogonal complement
for the actual error span. A stronger test should introduce the error
Gram <u_i|E*F|u_i> for labeled weight-at-most-four E,F and their action
on both partners, sharing entries whenever Pauli products coincide;
ultimately the branch matrix units must obey
(|u_i><u_j|)(|u_k><u_l|)=delta_jk |u_i><u_l|.
Independent mathematical review pending.
