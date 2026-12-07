# The complementary overlap fixes each edge diagonal

Fix the six retained sites and the five outside sites. Write M for the coefficient matrix of the pure two-copy vector across this split. Work in real swap eigenbases on both sides and let M_a = P_a M Pi_B for a fixed outside sign word B. Then the cross-sign entry for two retained words is

    W_ab^(BB) = ||M_a M_b^dagger||_F^2
              = Tr((M_a^dagger M_a)(M_b^dagger M_b)).

The right side is exactly the unnormalized diagonal overlap on the five-site side, with retained pattern B and the two outside patterns a and b. Transposing both reduced densities leaves this trace unchanged. This identity holds for arbitrary complex amplitudes. It uses the same diagonal law on both cuts. Thus after the layer averaging of the completion, every diagonal entry of X_ij is fixed by the law. The average for i=j excludes identical retained words.

For outside weight h, retained weights i,j and intersection t, take full sign shape (11-h-i-j+t,j-t,i-t,h+t). Apply the original overlap numerator with five-site exchange, comprising 5-h plus and h minus positions. Divide by its multinomial and both labeled subset selection counts. Average over t with weights binom(i,t)binom(6-i,j-t), omitting t=i=j on a same-layer edge and normalizing by binom(6,j)-indicator(i=j). This is an exact linear equality in the free-law model. At size i=j=0 or 6 there is no same-layer edge.

## Registered check

Use the point and revision of d02a16b. Test the odd weight pair (1,5) for a single outside minus. The perturbed completion assigns this edge zero. Reconstruct its required value from the five-site count formula. Independently check all layer degree sums by explicit enumeration of retained partners, with the six-site diagonal overlaps as controls. Use exact fractions, one process, no seed, 120 seconds and 1 GiB. Save the replay as experiments/cross_sign_complementary_overlaps.py.

The required averaged (1,5) edge diagonal is strictly positive, approximately 3.370051698902741e-10. The replay prints its exact fraction. The perturbed completion has a zero matrix on that edge, so it violates complementary-cut consistency despite passing every fractional-trace cut. The degree sums agreed for all 192 outside-weight and labeled retained-word choices. These sums leave the possibility of a different completion with the required diagonals open.
