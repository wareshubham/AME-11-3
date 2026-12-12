# Sampled equation lift of the joint 896-moment witness

Start at 4a0ed4eea78a7647d581fb9a608e7df5c1cf1. Hold its 896 rational Fourier, erasure and PPT coordinates fixed. Regenerate the 30,000 sampled six-copy antisymmetrizer rows using seed 113006 and the unchanged evaluator. Test each fully determined row by exact substitution. If there is an incompatibility, reconstruct its signed permutations independently and calculate how far at least one participating pinned moment must move in units of its width radius. If no wholly pinned row fails, try the archived common-equation fitter and replay any exact completion or separating dual. The other split and swap conditions remain outside this lift.

Use one core, one numerical thread, 1 GiB and 230 seconds. Build the width helper as in the preceding experiments. From the root run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 230s prlimit --as=1073741824 python3 -B experiments/joint-fourier-erasure-ppt-equation-lift/run.py /tmp/ame-two-lift-widths /tmp/ame-joint-fourier-equations.json /tmp/ame-joint-fourier-equations.json.gz

Publish the exact result, any checked certificate, and any numerical limitations.
