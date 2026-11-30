# Necessary cycle types and phases for AME(11,3) site symmetries

**Claim.** If a hypothetical AME(11,3) is an eigenvector of a nonidentity site permutation, its moved-site cycle type and eigenvalue \(\lambda\) must satisfy the table below. Fixed sites are omitted. The table gives necessary conditions.

| Moved-site cycle type | Necessary condition on \(\lambda\) |
| --- | --- |
| \(11\) | \(\lambda^{11}=1\) |
| \(10\) | \(\lambda^2=1\) |
| \(9\) | \(\lambda^9=1\) |
| \(8\), \(8+2\) | \(\lambda^2=1\) |
| \(7\) | \(\lambda^7=1\) |
| \(6+3+2\) | \(\lambda^3=1\) |
| \(5+5\), \(4+4\) | \(\lambda=1\) |
| \(4+4+2\) | \(\lambda^2=1\) |
| \(3+3+3\) | \(\lambda^3=1\) |
| \(2+2+2+2+2\) | \(\lambda^2=1\) |
| \(2+2+2+2\) | \(\lambda=1\) |

## A spectral constraint from disjoint sets

Let the permutation be a product of permutations \(U_A\) and \(U_B\) on disjoint sets with \(|A|,|B|\le 5\). If \(U_AU_B\psi=\lambda\psi\), then \(U_A\psi=\lambda U_B^\dagger\psi\). Taking the expectation in \(\psi\) gives
\[
3^{-|A|}\operatorname{Tr}U_A
=\lambda\,3^{-|B|}\operatorname{Tr}U_B^\dagger .
\]
The two normalized traces are strictly positive real numbers, since each permutation fixes at least the constant computational basis words and contributes only fixed words to the trace. As \(|\lambda|=1\), it follows that \(\lambda=1\). The same argument applied to each power gives equality of the normalized characters of the two factors. This argument uses just the maximally mixed marginals on \(A\) and \(B\). In particular, four disjoint swaps can also be treated by splitting them into two sets of two swaps.

## Cycle type and power checks

The [small-support exclusion](small-permutation-symmetry.md) rules out any permutation with a nonidentity power moving at most six sites. For cycle lengths \(a_1,\ldots,a_r\), a power with exponent \(k\) moves exactly \(\sum_{i:a_i\nmid k} a_i\) sites. The cycle types in the table are exactly the survivors of that test. The following exact enumeration reproduces them, with each partition represented as a nonincreasing tuple.

    from math import lcm

    def partitions(n, largest):
        if n == 0:
            yield ()
        for part in range(min(n, largest), 1, -1):
            for tail in partitions(n - part, part):
                yield (part,) + tail

    for moved in range(7, 12):
        for cycles in partitions(moved, moved):
            order = lcm(*cycles)
            if all(sum(a for a in cycles if k % a) > 6
                   for k in range(1, order)):
                print(cycles)

For types \(5+5\), \(4+4\), and four swaps, the disjoint-set trace test forces eigenvalue one. For types \(10\), \(8\), and \(8+2\), the square has moved-site type \(5+5\), \(4+4\), and \(4+4\), respectively. For \(4+4+2\), the square has four swaps. For \(6+3+2\), the cube has four swaps. The remaining phase restrictions follow from the permutation orders.
