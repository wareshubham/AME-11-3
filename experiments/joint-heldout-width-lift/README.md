# Bounded-width completion of both antisymmetrizer samples

Start at 24033cc4bb321294bc5ff740f223aa6f06908ff9. Fix the 896 shared values at 729c631. Regenerate the two sets of 30,000 six-copy antisymmetrizer occurrences at seeds 113006 and 113007 and impose their joint width bounds. Use the archived inward-radius residual LP and rational sparse repair, with at most two 45-second calls. Verify any completion through exact substitution, reconstruct held-out obstruction networks independently as spot checks, and independently re-evaluate any outward separator. Split, reflection, signed-sector and two-site constraints are outside this experiment.

One core, one thread, 2 GiB and 290 seconds. Use the archived width helper.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 290s prlimit --as=2147483648 python3 -B experiments/joint-heldout-width-lift/run.py /tmp/ame-two-lift-widths /tmp/ame-heldout-width.json /tmp/ame-heldout-width.json.gz

Archive exact completion or exact separator, and any bounded numerical failures.
