# Three-copy PPT feasibility with the erasure moments fixed

Pin input 743a02ddc49edf0cb33053433cdcf5541b9bbcbc. Audit the latest two-site contraction witness against the 303 three-copy positivity blocks of Shub Ware's positivity bridge. Then retain only the third moments among the 105 fixed erasure coordinates and allow the rest of the 24 third moments to move. Test whether this section has a common three-copy PPT assignment inside the existing width bounds. A rational feasible point will establish consistency at three copies for these pins. A rational sum of positive Gram tests with an exact outward bound on the free variables can separate the section. A numerical solve alone has no proof status.

Use the existing moment transform, the archived raw verification of projector probabilities and principal minors, and Clarabel 0.11.1 for one numerical proposal. For a candidate witness verify all 303 blocks, the affine equations, pins and radii exactly. For any proposed separation, verify the rational Gram factors and combine their exact affine coefficients before taking the width envelope. Use seed 113006 only to reconstruct the input coordinate order. One CPU core, one numerical thread, 1 GiB of memory and 230 seconds total.

From repository root, use the width helper build from the two-site experiment and run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 230s prlimit --as=1073741824 python3 -B experiments/free-erasure-ppt-section/run.py /tmp/ame-two-lift-widths /tmp/ame-erasure-ppt.json

Archive the script and exact results. Shared Fourier feasibility and a common higher-copy lift are outside the experiment.
