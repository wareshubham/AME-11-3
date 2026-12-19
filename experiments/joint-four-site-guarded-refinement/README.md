# Guarded degree-four refinement

Start at bcf6d9d3d840c7eb029169b97e848e8b09981380. Keep the same 144,293 coordinates and 896 shared values. Seed a rational support at each of the 180 passing degree-three Grams at the verified incumbent. Retain the previous degree-four supports, magnitude bounds, sampled equations and positivity model. Continue the anchored fit for up to six 45-second calls. If the final recovered candidate still fails earlier projections, test its exact convex interpolants at weights 1/2, 3/4 and 7/8 toward that candidate from the verified incumbent. Retain only an improvement that passes all earlier checks. Independently replay a retained point on raw networks. Numerical failure is inconclusive.

Seeds 113006 and 113007, one core, one thread, 2 GiB and 295 seconds.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-four-site-guarded-refinement/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-four-site-guarded.json /tmp/ame-four-site-guarded.json.gz

Archive exact result or bounded diagnostics.

## Verified outcome

An exact interpolation at weight 3/4 toward the sixth recovered point reduced the degree-four violations from 61 to 30. The other 150 degree-four projections are certified, and all 180 coupled degree-three projections still pass. The interpolation at weight 1/2 retained all degree-three projections and had 43 degree-four violations. The weight 7/8 failed one degree-three projection. The sixth recovered point itself had nine degree-four violations and one degree-three violation.

The raw-network replay preserved all 896 fixed shared values, both 30,000-occurrence equation samples, the reflection and split tests, 3,960 signed determinants, 180 degree-two projections, 1,980 degree-three star projections, and all 29,700 occurrences in the coupled triple projections. The remaining 30 degree-four violations leave simultaneous feasibility at this support open.

The guard uses the [coupled triple audit](../joint-disjoint-triple-audit/README.md). The endpoints come from the [full triple overlap assignment](../joint-all-triple-overlap-lift/assignment.json.gz) and the sixth call of this run, which continues the [earlier degree-four fit](../joint-four-site-swap-lift/README.md). The [exact replay report](result.json) and [rational assignment](assignment.json.gz) record the evidence. With the same input tables, replay the archived assignment without solving the LP.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 190s prlimit --as=2147483648 python3 -B experiments/joint-four-site-guarded-refinement/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths experiments/joint-four-site-guarded-refinement/result.json experiments/joint-four-site-guarded-refinement/assignment.json.gz --verify
