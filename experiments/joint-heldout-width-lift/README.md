# Bounded-width completion of both antisymmetrizer samples

Start at 24033cc4bb321294bc5ff740f223aa6f06908ff9. Fix the 896 shared values at 729c631. Regenerate the two sets of 30,000 six-copy antisymmetrizer occurrences at seeds 113006 and 113007 and impose their joint width bounds. Use the archived inward-radius residual LP and rational sparse repair, with at most two 45-second calls. Verify any completion through exact substitution, reconstruct held-out obstruction networks independently as spot checks, and independently re-evaluate any outward separator. Split, reflection, signed-sector and two-site constraints are outside this experiment.

One core, one thread, 2 GiB and 290 seconds. Use the archived width helper.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 290s prlimit --as=2147483648 python3 -B experiments/joint-heldout-width-lift/run.py /tmp/ame-two-lift-widths /tmp/ame-heldout-width.json /tmp/ame-heldout-width.json.gz

Archive exact completion or exact separator, and any bounded numerical failures.

## Verified outcome

A rational assignment on 132,214 nonconstant coordinates preserves the 896 shared values and satisfies both sets of sampled equations and all magnitude bounds. Exact substitution covers all 12,507 nonzero rows among the 60,000 occurrences. The two rows previously used to exclude the 76,547-coordinate point were individually reconstructed from raw networks. Both have zero residual on the new assignment. The replay also checks the width exponents of their nine nonconstant inputs using the independent subset dynamic program. [Exact assignment](assignment.json.gz) · [Replay counts](result.json)

The first LP used the archived 1 percent inward buffer. The first rational reconstruction satisfied every exact magnitude bound. The fit reuses Shub Ware's [six-copy equations](../six-copy-contractions-2026-12-08/README.md) and the [previous common-equation solver](../free-erasure-common-equations/README.md).

The gzip indices follow the sorted union of shared keys and nonconstant keys of both row samples. Missing indices represent zero. The SHA-256 is `fd7bb87b929cee57e96701af66a3ac0b165d42bbb6df2741db8b86c4b1792a9d`. Append `--verify` to the registered command and use the published paths for an optimizer-free replay. Compatibility of the combined equations with the omitted-moment positivity tests remains open.
