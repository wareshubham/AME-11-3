# A simplex construction for a shared six-copy moment table

The [shared cubic-table model](https://github.com/wareshubham/AME-11-3/blob/a44e2b9744ee46a586d9f2107985c520ec8a333a/handovers/six-copy-layer-moments/HANDOVER.md) adds six-copy moments to the cross-sign overlaps for retained weight layers. This note gives a direct rational construction of the auxiliary table for a fixed four-copy point when the layer Gram is sufficiently diagonally dominant.

For a fixed outside weight, let \(t_i\) be the retained layer traces and \(G_{ij}\) their Gram in the unscaled projector units of the handover. Assume \(G_{ij}\ge0\), \(\sum_jG_{ij}=t_i\), and \(2\sum_{j\ne i}G_{ij}\le t_i\). On the simplex of retained layers, place mass \(4G_{ij}\) at \((e_i+e_j)/2\) for \(i<j\), and mass \(t_i-2\sum_{j\ne i}G_{ij}\) at \(e_i\). The measure has total mass \(\sum_i t_i\). Its first and second moments are \(t_i\) and \(G_{ij}\). Its third moments
\[
 T_{ijk}=\int x_i x_j x_k\,d\mu(x)
\]
are nonnegative, symmetric, satisfy \(\sum_k T_{ijk}=G_{ij}\), and give a positive matrix \((T_{ijk})_{ij}\) for each \(k\). Indeed each integrand for that matrix is \(x_k xx^{\mathsf T}\succeq0\). These are the table conditions other than the integer-count rows.

For any union of layers, write \(t,u,v\) for the sums of the first, second and third moments on that union. The indicator sum \(\sum_{i\in I}x_i\) is \(0,1/2\), or \(1\) on this measure. Since \(a^3=(3/2)a^2-(1/2)a\) at all three values, \(v=(3u-t)/2\). The raw-count third centered moment in the [integer constraints](cross-sign-six-copy-count-constraints.md) is consequently zero. This need not be allowed by the integer rows, so those rows still require exact verification.

Each cubic count expression is a quadratic in the integer parameter \(j\). Its leading coefficient is \(t-\ell\) or \(b-t\), for lower and upper endpoint \(\ell,b\), respectively. When this coefficient is positive, testing the two integers adjacent to the rational vertex suffices for every \(j\). If it vanishes, check that the linear coefficient vanishes and test the constant; a nonconstant linear expression fails on some integer. This provides an exact alternative to a finite window of \(j\)'s.

## Registered fixed-point check

Test the construction on the [fractional-cut perturbation of the archived completion](cross-sign-fractional-cut-perturbation.md), using the four-copy count input and ordering at aa50fb86. For each of the six outside sizes, recover the layer Gram using the perturbed edge diagonals and the exact row sums. Verify the measure weights, the reconstructed first and second moments, the third-table identities and positivity, and both count polynomials for every integer \(j\) and every nonempty proper layer union. Use one process, exact rational arithmetic, no seed, a 120-second wall bound and 1 GiB address-space cap. Record a failing union and \(j\) or confirm passage. This checks an auxiliary table at a fixed law only and does not rerun the free-law solver.

## Tree-supported follow-up

The midpoint construction triggered a negative-weight check on the archived inputs. There is an alternative that uses the tree support of the perturbed completion. If \(i\) is a leaf with neighbor \(j\), put \(d=G_{ii}\) and \(e=G_{ij}\). For \(d>0\), subtract the rank-one matrix \((d,e)^{\mathsf T}(d,e)/d\) on coordinates \(i,j\). It removes the leaf and reduces \(G_{jj}\) by \(e^2/d\). The remainder is positive by Schur complement. Each removed matrix is a simplex second moment with mass \((d+e)^2/d\) at \((d,e)/(d+e)\), so no square roots are needed. A final isolated diagonal entry becomes a vertex mass. A zero leaf diagonal forces its edge to vanish by positivity. This construction requires only that \(G\) is positive and supported on a tree with nonnegative edges. It also preserves the first moments by the row sums.

Register this follow-up with the same inputs and budget. Check positivity and the nonnegative masses directly, recover every Gram entry and the third-table row sums, and test both count polynomials at the two nearest integers to their vertices. Retain any failed midpoint or tree check. This is a separate fixed-point test, with the original free-law search untouched.

The first tree order reproduces all Gram entries and shared-table identities. It fails four integer rows, constituting two complementary pairs. Their outside weights and retained layer unions are \(2:\{4\},\{0,2,6\}\) and \(3:\{5\},\{1,3\}\). The lower-row violations for the singleton unions have \(j=327,28\) and approximate residuals \(-0.1344600,-0.2416865\), respectively, with exact negative signs.

Register enumeration of all leaf-removal orders on each of the two small layer trees and all six outside weights, under the same exact arithmetic and resource budget. Select the first passing table at each outside weight, if any, and retain the counts of failed orders. This tests finitely many explicit tables. A failure does not exclude a table outside this construction.

## Exact result

A tree order passes at every outside weight. The exact enumeration gives:

| Outside weight | Orders tested | Orders passing all integer rows | First passing order |
| ---: | ---: | ---: | --- |
| 0 | 12 | 12 | \(0,4,2,6\) |
| 1 | 4 | 4 | \(1,3,5\) |
| 2 | 12 | 2 | \(0,6,2,4\) |
| 3 | 4 | 1 | \(1,3,5\) |
| 4 | 12 | 12 | \(0,4,2,6\) |
| 5 | 4 | 4 | \(1,3,5\) |

All reconstructed first and second moments and the shared-table row sums agreed exactly. Nonnegative rational masses certify the six-copy PSD slices. Checking the two vertex-adjacent integers for each polynomial used 2,304 evaluations across the 48 attempted tables, including 26 negative values on the rejected orders.

The selected orders and leaf rule specify an exact rational auxiliary table for each weight. Thus the perturbed archived completion passes the linked cubic-table conditions and the integer rows for every integer \(j\) in this reduced model. The archived four-copy law still fails the separate variance equality. The table does not certify feasibility of a common six-copy moment operator or of the full free-law system.
