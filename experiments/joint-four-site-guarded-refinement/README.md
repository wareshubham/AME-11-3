# Guarded degree-four refinement

Start at bcf6d9d3d840c7eb029169b97e848e8b09981380. Keep the same 144,293 coordinates and 896 shared values. Seed a rational support at each of the 180 passing degree-three Grams at the verified incumbent. Retain the previous degree-four supports, magnitude bounds, sampled equations and positivity model. Continue the anchored fit for up to six 45-second calls. If the final recovered candidate still fails earlier projections, test its exact convex interpolants at weights 1/2, 3/4 and 7/8 toward that candidate from the verified incumbent. Retain only an improvement that passes all earlier checks. Independently replay a retained point on raw networks. Numerical failure is inconclusive.

Seeds 113006 and 113007, one core, one thread, 2 GiB and 295 seconds.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-four-site-guarded-refinement/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-four-site-guarded.json /tmp/ame-four-site-guarded.json.gz

Archive exact result or bounded diagnostics.
