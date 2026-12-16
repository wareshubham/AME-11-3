# Held-out antisymmetrizer equations for the expanded two-site witness

Start at 58428012a23ccd692cb93e259c746bfaa712551a. Replay the indexing of its 76,547-coordinate point at seed 113006. Generate 30,000 fresh six-copy qutrit antisymmetrizer occurrences at seed 113007. Compare against the exact normalized signed rows of the training sample. Audit new rows through exact substitution on the 896 shared coordinates and the full expanded point separately, using independent outward width bounds on omitted terms. Prefer a fully specified contradiction when selecting examples. Independently regenerate each selected raw network, and separately calculate any width exponent used in its certificate. An exclusion covers the specified fixed assignment.

One core, one thread, 2 GiB and 280 seconds. Reuse the frozen mirror and width helpers. No fitting.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 280s prlimit --as=2147483648 python3 -B experiments/joint-expanded-heldout-equations/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-expanded-heldout.json

Archive audit counts and exact certificates.

## Verified outcome

Of 6,567 nonzero held-out equation occurrences, 1,275 duplicate a training equation up to multiplication by a nonzero scalar. The remaining 5,292 occurrences represent 4,816 distinct equations. Of these occurrences, 134 are fully specified on the expanded witness and 85 have nonzero residuals. Outward magnitude bounds exclude another 69 occurrences with missing inputs. On the 896 shared coordinates, every individual width envelope contains zero. [Exact audit and certificates](result.json)

For example, write $x_j$ for the moment with key $(4,(0,0,0,0,1,j,16,16,16,16,17))$. Zero-based held-out occurrence 1759 implies

$$
x_6-x_7-x_8+x_9=0.
$$

The raw replay composes the 24 signed permutations on the four selected qutrit wires and reduces each resulting network. The local antisymmetrizer vanishes because the fourth exterior power of a three-dimensional space is zero. The exact residual of the displayed normalized equation at the archived point is $612686168538713/1594323000000000000000$. All four inputs are present in the expanded witness, so changing its missing coordinates cannot fix this equation.

The audit reuses the repository's [six-copy antisymmetrizer construction](../six-copy-contractions-2026-12-08/README.md), [independent raw verifier](../free-erasure-lift-audit/README.md) and [width bounds](../six-copy-order-bounds/README.md). The fixed witness is excluded by this larger set of necessary equations. Feasibility with free moments, including unrestricted AME(11,3), remains open.
