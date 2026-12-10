# Joint erasure and PPT witness in the sampled contraction model

Start at 27c207c704a2506854299968d647f683fd8d701a. Pin its 123 exact moments and release all other terminal values. Test simultaneous feasibility with the 30,000 sampled six-copy rows, magnitude bounds, reflection norms and closures, all 3,960 single-site sector determinants and all 180 two-site boundary Grams. Use seed 113006 and the frozen raw diagram generators. This differs from the earlier lift, whose 105 pinned values were incompatible with three-copy positivity.

Check every sampled equation that is wholly specified by the pins. If a row is inconsistent, independently reduce its signed permutations and record a short exact certificate. Otherwise start at the archived positive two-site point, replace the 123 pinned entries and fit the remaining values with the stabilized anchored LP. Use at most six 45-second rounds, one core and one numerical thread, 1 GiB of memory and 300 seconds wall time. Keep the 1/50 relative diagonal buffer. A rational candidate must pass independent replay of all sampled constraints. A failed sufficient LP provides no impossibility claim. The 2,048 shared Fourier blocks remain outside this experiment.

Build the width and mirror helpers as in the [previous two-site experiment](../free-erasure-two-site-lift/README.md). From the repository root run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 300s prlimit --as=1073741824 python3 -B experiments/joint-erasure-ppt-contraction-lift/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-joint-ppt-lift.json /tmp/ame-joint-ppt-lift.json.gz

Archive exact results and the attempts.

The first sufficient LP reported infeasibility after one round. To localize this outcome, use a bounded necessary-equation screen on the same 123 pins. Allow every other sampled moment to move within the width envelope. Use the previous common-equation solver's two LP attempts and exact rational recovery or dual replay. A feasible point for these equations isolates the remaining issue to the additional positivity constraints or the sufficient approximations. An exact separator based on the outward radii excludes the fixed section outright.

Run the same command with --equations, using a separate report and witness path. Keep the same seed, one core, one library thread, 1 GiB and a 150-second bound for this diagnostic. Archive it alongside the sufficient-fit report.
