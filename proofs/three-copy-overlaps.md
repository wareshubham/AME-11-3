# Feasibility of all five grouped swap tests

The experiment log contains one ternary adjacency matrix G for each overlap.
Read its upper rows in order, reflect across the diagonal, and fill the diagonal
with zeros. In site order the block sizes are 6-k, 6-k, k, k-1 for overlap k.

Use the normalized state with amplitude at x equal to
3^(-11/2) times exp(2 pi i sum_{i<j} G_ij x_i x_j / 3).
For each block union and its complement take the smaller side A and call the
other side B. In the partial trace an off-diagonal entry indexed by u,v on A
contains the sum over y on B of the character with frequency (u-v)G_AB.
Full row rank over GF(3) makes this sum zero for every u distinct from v.
Every diagonal entry is 3^(-|A|). The larger side has the same nonzero
spectrum by purity. The script verifies full row rank for every cut required.

Consequently every union marginal is flat on its support. Its extension
by the identity acts on the state as multiplication by its purity. Contracting
the two outer copies of a product of different-pair swaps gives the product
of the two extended marginals on the middle copy, hence the required product
of purities. Single swaps give purity by direct contraction. All remaining
moments are furnished by the same graph state within each overlap test.
The matrix indexed by words is a Gram matrix of permutations acting on the
third tensor power of this state, so it is positive semidefinite and respects
global copy symmetry. The construction extends to any copy count if the only
target data imposed are flat spectra for these block unions.

These are separate feasibility certificates. AME requires one common state
for every labeled cut. Independent review pending.
