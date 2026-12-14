# Projection using normalized reflection closures

Start at 9929536ef04686098580f26acc7e9691bc4e8b7b. Test whether the normalization-only reflection argument first archived in a55b6ea yields additional exact necessary affine inequalities on the same 896 shared moment keys. Use the frozen seed 113006, all 30,000 sampled antisymmetrizer occurrences and the archived reflection cuts. Orient both signs of each row. For a width-free certificate, require every omitted coefficient to be positive and its moment to have a sampled reflection cut. At least one omitted term must have a strictly positive closure bound obtained by closing to the normalized constant. Compare normalized affine forms against a55b6ea and report exact violations at the earlier shared 896-value witness. Independently recompute each retained signed row and closure using the raw reducers. No fitting or change to the evaluators.

One core, one numerical thread, 1 GiB and 180 seconds.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 180s prlimit --as=1073741824 python3 -B experiments/joint-normalized-closure-projection/run.py /tmp/ame-two-lift-mirrors /tmp/ame-normalized-closure.json

Archive the exact projected inequalities and their raw certificates, or record the bounded negative outcome.

## Result

The 284 sampled reflection keys include 249 with a strictly positive lower bound from a closure to the normalized constant. Across 30,000 draws, 101 nonzero row occurrences yield width-free affine cuts on the shared keys. After positive rescaling and deduplication, four cuts remain. Three are additional to the cut in [a55b6ea](../joint-supported-full-positivity/README.md). All four were independently reduced from their raw signed networks and reflection closures. [Exact certificates](result.json)

Let $y_j$ denote the moment with key $(4,(0,0,0,0,0,7,9,9,9,9,j))$. Zero-based sample 5377 gives

$$
1+3^{15}(y_{16}-2y_{17}-y_{18}+y_{23})=0.
$$

Closing the reflection of $y_{23}$ to the constant has five splices and six identity pairs, so $y_{23}\geq 3^{-16}$. Thus $y_{16}-2y_{17}-y_{18}\leq -4/3^{16}$. The exact excess at the old shared point is $552678203/21523360500000000$. Its three retained coordinates are disjoint from the three in the earlier obstruction. The other two new cuts pass at that point. The four inequalities leave the unrestricted question open.

The replay uses the sampled reducers and the independent raw reducers archived in the reflection and joint-projection experiments. It needs no numerical solver. The first runner invocation imported an unnecessary fitter and stopped because Clarabel was absent. The final runner loads the reflection evaluators directly.
