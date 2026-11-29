# A hypothetical AME(11,3) has complex border rank at least 244

The [nested-span projector argument](product-border-rank-261.md) strengthens
this bound to 261. The product-vector argument below gives an independent
exclusion of equality in the elementary flattening bound.

Here a product term is a tensor of eleven arbitrary single-qutrit vectors.
Border rank at most r means being a norm limit of sums of at most r such
terms. Neither mutual orthogonality nor bounded coefficients is assumed.
A five-versus-six flattening gives the elementary lower bound 243. The
following argument excludes equality, even for limits.

## Product vectors in the six-site image

For a set S of six sites the marginal has form P/243 by Schmidt
decomposition, with P the orthogonal projector onto a 243-dimensional
space E. Tr_i P = I on the other five sites for every i in S.
Suppose E contains a unit product vector v. Subtract |v><v| from P
to get the orthogonal projector R onto E intersect v-perp. For each i,
Tr_i R = I - |v_rest><v_rest|. Its expectation in v_rest is zero;
positivity implies that R annihilates the whole fiber
H_i tensor v_rest. Hence for every w in E the contraction of w against
v_rest on the other sites is proportional to v_i.

Two distinct product rays in E must therefore be locally orthogonal on
at least two sites. If they were orthogonal on exactly one site, contract
on the other five to violate proportionality at that site. If they were
orthogonal nowhere, choose any site at which their factors are not
parallel and use the same argument. Also E contains no nonradial tangent
at v to the cone of product vectors: after subtracting a multiple of v,
a tangent is a sum of six single-site variations perpendicular to v_i;
contracting the other five factors isolates and forces each variation to
vanish.

## Passage to a limit

Suppose sums of at most 243 product terms converge to psi. Normalize all
local factors, carrying their scales into the coefficients. For sufficiently
large indices every six-site flattening has rank exactly 243: the limit
has that rank and the term count bounds the rank above. Hence there are
exactly 243 nonzero terms; for each S their six-site factors are independent
and span the flattening image E_n(S). These subspaces converge to E(S)
by the nonzero singular-value gap at the limit. Take a common subsequence
on which all local unit factors converge, using compactness.

For each S, two different term labels cannot converge to the same six-site
product ray. Otherwise their distinct rays in E_n(S) give a nonradial
product tangent in E(S). Explicitly, in a chart at v normalize each local
factor to have inner product one with v_i. The local displacements from
v_i then tend to zero. Subtract the two rescaled products and divide by
the Euclidean norm of the tuple of differences of local displacements.
After a subsequence the single-site variations form a unit tangent, while
all terms involving two or more displacements tend to zero by telescoping.
This vector belongs to the limiting subspace and contradicts the tangent
condition above.

Thus on every six-site subset each pair of limiting terms has at least
two locally orthogonal positions. Globally it must have at least seven:
with six or fewer one could choose six sites containing at most one.
In particular the limiting eleven-site unit products are orthonormal.
Their Gram matrices approach the identity, so bounded norms of the
approximating tensors bound the coefficient vectors (even if initially
allowed to diverge). Pass to convergent coefficients. The result is an
orthonormal product expansion of the limit with at most 243 terms. At
least one term has squared coefficient >=1/243, equal by orthonormality
to its squared overlap with psi. This contradicts the product-overlap
upper bound 1/729, which holds for every product vector, since each
belongs to some product basis.

This is a lower bound for unrestricted complex border rank, and hence
also for tensor rank. The earlier support bound concerns expansion in a
single product basis and alone does not imply this result. The argument
gives no existence verdict at border rank 244 or higher. Independent
review pending. [Product-overlap bound](product-overlap.md)
