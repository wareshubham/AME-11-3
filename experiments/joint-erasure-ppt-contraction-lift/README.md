# Joint erasure and PPT witness in the sampled contraction model

Start at 27c207c704a2506854299968d647f683fd8d701a. Pin its 123 exact moments and release all other terminal values. Test simultaneous feasibility with the 30,000 sampled six-copy rows, magnitude bounds, reflection norms and closures, all 3,960 single-site sector determinants and all 180 two-site boundary Grams. Use seed 113006 and the frozen raw diagram generators. This differs from the earlier lift, whose 105 pinned values were incompatible with three-copy positivity.

Check every sampled equation that is wholly specified by the pins. If a row is inconsistent, independently reduce its signed permutations and record a short exact certificate. Otherwise start at the archived positive two-site point, replace the 123 pinned entries and fit the remaining values with the stabilized anchored LP. Use at most six 45-second rounds, one core and one numerical thread, 1 GiB of memory and 300 seconds wall time. Keep the 1/50 relative diagonal buffer. A rational candidate must pass independent replay of all sampled constraints. A failed sufficient LP provides no impossibility claim. The 2,048 shared Fourier blocks remain outside this experiment.

Build the width and mirror helpers as in the [previous two-site experiment](../free-erasure-two-site-lift/README.md). From the repository root run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 300s prlimit --as=1073741824 python3 -B experiments/joint-erasure-ppt-contraction-lift/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-joint-ppt-lift.json /tmp/ame-joint-ppt-lift.json.gz

Archive exact results and the attempts.

The first sufficient LP reported infeasibility after one round. To localize this outcome, use a bounded necessary-equation screen on the same 123 pins. Allow every other sampled moment to move within the width envelope. Use the previous common-equation solver's two LP attempts and exact rational recovery or dual replay. A feasible point for these equations isolates the remaining issue to the additional positivity constraints or the sufficient approximations. An exact separator based on the outward radii excludes the fixed section outright.

Run the same command with --equations, using a separate report and witness path. Keep the same seed, one core, one library thread, 1 GiB and a 150-second bound for this diagnostic. Archive it alongside the sufficient-fit report.

## Verified outcome

One rational assignment on 64,339 coordinates preserves all 123 joint erasure and PPT moments, satisfies all 30,000 sampled equations and obeys every individual magnitude bound. The optimizer-free replay checked every row and squared radius. This implies that any obstruction to the full lift would have to use information beyond these sampled equations and individual radii. [Exact equation report](equations.json) · [Rational assignment](equations-assignment.json.gz)

The first stabilized sufficient LP reported infeasibility with the reflection, sector and projection conditions present. There were no wholly pinned equations. This numerical result leaves compatibility with the exact Gram inequalities open. [Sufficient-fit record](result.json)

The lift reuses the [two-site setup](../free-erasure-two-site-stable/README.md) and [sampled equation solver](../free-erasure-common-equations/README.md). The three-copy block model comes from Shub Ware's [positivity bridge](../three-copy-positivity-bridge/README.md).

The gzip indices follow the sorted union of nonconstant sampled row keys and the 123 pinned keys. Missing indices represent zero. The SHA-256 is 4e19cf1e2c2023fc10cbcfe4227795ab4168863e5e53746d9d792bd6cc3160bd. Append --equations --verify to the registered command and substitute the published equation report and gzip paths to replay it without solving.
