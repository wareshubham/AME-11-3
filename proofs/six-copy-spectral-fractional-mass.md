# Fractional spectral mass sharpens the finite-dimension bounds

Use the notation of [Shub Ware's integer spectral bound](six-copy-spectral-multiplicities.md), with y_i=(x_i-u)/(1+u), K=Dp and α=K−floor(K). For any real y≥−1 set z=y² and write {z} for its fractional part. With f(t)=t−t^(3/2) on [0,1], one has z(1+y)≥f({z}). For z≤1, y≥−sqrt(z) gives the bound, including z=1 because f(0)=f(1)=0. For z>1 the allowed y is positive and z(1+y)≥1≥f({z}).

The function f is concave and vanishes at both endpoints. Among vectors in [0,1]^D with fixed sum, a minimum of Σ f is attained with at most one coordinate strictly between 0 and 1. To see this, vary any two interior coordinates along the line that preserves their sum. Concavity allows an endpoint move without increasing the sum, and each move eliminates at least one interior coordinate. The fractional part of Σ {z_i} is α. It follows that

    (1/D) Σ_i (x_i+1)(x_i-u)^2 ≥ ((1+u)^3/D) (α−α^(3/2)).

Substitute this term for δ in the cubic bound and in the fifth-degree bound, including the positive factor 2u²−u+3/4 for degree five. Reflect the spectrum to obtain upper bounds. These inequalities hold on each labeled cut before site averaging, with identical constants over the cut class.

For 0<α≤1/2 the ratio f(α)/α is 1−sqrt(α) ≥ 1−1/sqrt(2). For 1/2≤α<1, the ratio f(α)/(1−α) is α/(1+sqrt(α)), which increases and has the same value at 1/2. Hence the new gap is strictly larger than the previous (4/15) min(α,1−α) wherever α is nonzero. The coefficient 1−1/sqrt(2) exceeds 4/15 since 1/2 < (11/15)^2.

## Registered replay

Use immutable input 0b98c4c95e7095470bcc296a27b300fc5113ce61. Reconstruct the nine published scalar spectra from their rational masses. Verify all 324 principal minors independently by the Leibniz determinant formula. Recompute every previous cubic increment and its corresponding fifth increment. Test the new degree-three and degree-five lower and upper endpoints using rational comparisons against the square-root expression. This checks the archived standalone scalar assignment. No optimizer or random seed, one process, a 128 MiB address-space cap and a 20-second wall limit.

From the repository root run:

    timeout 20s prlimit --as=134217728 python3 -B experiments/six-copy-fractional-mass/replay.py experiments/six-copy-spectral-moments/spectra.json experiments/six-copy-spectral-moments/replay.json /tmp/ame-fractional-mass.json

Save the reproducible results in experiments/six-copy-fractional-mass/result.json.

## Exact replay result

The replay rebuilt Shub Ware's nine scalar measures from their 46 rational atoms. It reproduced all 18 previous cubic increments, verified all 324 principal minors and found that all 36 stronger cubic and fifth-moment bounds pass. Fifteen of the 18 directional gaps strictly improve, affecting both odd degrees. On the (2,4,5) lower endpoint, for example, the fractional part is 5/17 and the new normalized residual threshold is 5/17 − (5/17)^(3/2).

The strengthened inequalities are necessary for every unrestricted candidate. The audit concerns the standalone scalar measures. Compatibility of the sharpened bounds with the full joint contraction assignment was outside this replay. [Exact comparisons](../experiments/six-copy-fractional-mass/result.json)
