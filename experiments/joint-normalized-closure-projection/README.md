# Projection using normalized reflection closures

Start at 9929536ef04686098580f26acc7e9691bc4e8b7b. Test whether the normalization-only reflection argument first archived in a55b6ea yields additional exact necessary affine inequalities on the same 896 shared moment keys. Use the frozen seed 113006, all 30,000 sampled antisymmetrizer occurrences and the archived reflection cuts. Orient both signs of each row. For a width-free certificate, require every omitted coefficient to be positive and its moment to have a sampled reflection cut. At least one omitted term must have a strictly positive closure bound obtained by closing to the normalized constant. Compare normalized affine forms against a55b6ea and report exact violations at the earlier shared 896-value witness. Independently recompute each retained signed row and closure using the raw reducers. No fitting or change to the evaluators.

One core, one numerical thread, 1 GiB and 180 seconds.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 180s prlimit --as=1073741824 python3 -B experiments/joint-normalized-closure-projection/run.py /tmp/ame-two-lift-mirrors /tmp/ame-normalized-closure.json

Archive the exact projected inequalities and their raw certificates, or record the bounded negative outcome.
