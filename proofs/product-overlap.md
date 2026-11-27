# A 729-term lower bound in every product basis

Fix any product measurement and any reference string. Write D for the
Hamming distance of the measured outcome from this string. Each of the
eleven mismatch indicators has mean 2/3 and any five are independent.
Consequently every polynomial of D of degree at most five has the same
expectation as for a binomial random variable with parameters 11 and 2/3.

Take R={5,6,8,9,11} and P(d)=product over r in R of (r-d)/r. On the integer
interval from 0 through 11 this is nonnegative: the first two adjacent
roots form one nonnegative quadratic, the next two another, and 11-d
is nonnegative. P(0)=1. Therefore the probability of the reference string
is at most E[P(D)]=1/729, by the finite binomial sum in product_overlap.py.
Every product vector belongs to some product basis, so the squared overlap
with every normalized product vector obeys this bound. In particular at
least 729 nonzero amplitudes are necessary in every product basis.

At exactly 729 terms every probability on the support is 1/729. Applying
the equality condition to each support string shows that every distance
between distinct support strings lies in R. The shell masses around each
support string are uniquely determined by degree-five Lagrange interpolation
on {0} union R. The neighbor counts at distances 5,6,8,9,11 respectively
are 132,132,330,110,24. Projection on any five sites has three strings per
outcome by uniformity.

For sharpness of the point-mass test alone, place the recorded shell masses
uniformly on each entire shell around a fixed reference. The mismatch set
is exchangeable and the first five binomial moments match the independent
law. Inclusion-exclusion gives the correct joint probabilities for any five
mismatch indicators. At every mismatch choose one of the two other symbols
uniformly and independently; every five measured symbols are then uniform.
This classical witness attains the point-mass bound at the reference. It
does not certify a pure state with the required off-diagonal marginals.
Independent review pending.

The equality-case minimum distance five also makes the support a perfect
two-error-correcting ternary code. Radius-two Hamming balls about distinct
support strings are disjoint, each has 1+22+4 binom(11,2)=243 strings, and
729 times 243 equals 3^11. Hence the balls partition the full outcome space.
This deduction assumes neither linearity of the support nor restricted phases.
