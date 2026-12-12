# Free shared Fourier, erasure and PPT moments

Start at 5f5c5a68938a679fe6e36ab137a5c96f47d044a1. Release all archived moment pins. Use a single keyed assignment for the 818 shared Fourier coordinates and the 123 spectral, erasure and three-copy PPT coordinates. Keep the original width bounds, both erasure Grams, all earlier spectral and fractional checks, the 303 positivity blocks, and all 2,048 Fourier masks. The constant moment is one.

Use Clarabel 0.11.1 to propose a common point or a dual direction. Keep structurally zero rows compressed as in the frozen fitting code. Scale each affine block by a positive rational constant, and retain the scaling for any exact dual. Recover rational values and check every block with independent raw Fourier gluing and principal minors, the original erasure Gram formulas and the original PPT replay. Use exact widths and exact outward envelopes for any claimed dual. A numerical solution alone is inconclusive. The full sampled equations and their additional Grams are outside this run.

No additional seed. One core and one numerical thread, 1 GiB of memory and 270 seconds wall time. Build the width helper as in the preceding experiment. Run from the root:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 270s prlimit --as=1073741824 python3 -B experiments/joint-free-fourier-erasure-ppt/run.py /tmp/ame-two-lift-widths /tmp/ame-free-fourier-ppt.json

Archive the outcome, rational assignment or exact separator and the independent replay.
