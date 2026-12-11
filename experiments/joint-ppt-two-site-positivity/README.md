# Joint erasure–PPT lift through the two-site projections

Start at a9c17ba9104bf0dbb8078529e4d8c044f31508b2. Freeze its 123 erasure–PPT moments. Retain both split families, sampled equations, reflection signs and closures, signed swap sectors and width bounds. Add the 180 two-site projection Grams. Use seed 113006 and unchanged diagrams. Audit the starting assignment on known squared overlaps before fitting. Use six anchored LP rounds at most, each with the existing 45-second limit and the 1/50 diagonal buffer. Verify any recovered assignment on the uncentered Grams and independently replay both split families. A numerical failure is inconclusive. The 2,048 shared Fourier blocks are outside this experiment.

Use one core, one numerical thread, 1 GiB and 280 seconds. Build the helpers as in the [preceding fit](../joint-ppt-sampled-positivity/README.md). From the repository root run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 280s prlimit --as=1073741824 python3 -B experiments/joint-ppt-two-site-positivity/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-ppt-projections.json /tmp/ame-ppt-projections.json.gz

Archive the report and any exact certificate.

## Verified outcome

A shared rational point on 64,946 contraction coordinates preserves the 123 erasure and PPT moments and satisfies all 180 two-site projection Grams. The combined replay also checks 30,000 sampled equations, 64,946 width bounds, both split families totaling 53,395 tests, 284 reflection signs, 445 closures and 3,960 signed single-site determinants. Both copy classes have strictly positive minimum projection slack. [Exact witness](assignment.json.gz) · [Replay counts](result.json)

The starting assignment violates 46 of the bounds using only assigned overlap terms. Twenty occur at fully specified cuts. The five anchored recoveries have 37, 33, 11, 5 and 0 exact failures, respectively. The first four points are retained as failed attempts in the log. The final replay uses raw doubled networks and uncentered Gram elimination, following Shub Ware's [spectral and projection work](../six-copy-spectral-moments/README.md) and the [preceding signed-sector lift](../joint-ppt-sampled-positivity/README.md).

Indices are the sorted union of the preceding joint positivity keys and the nonconstant two-site diagram keys. Missing entries represent zero. The SHA-256 is 446363396f608de433b9523da73c75874b10e2fece502b01d6f95819839b9eca. Append --verify to the command and use the published report and assignment paths to verify without the optimizer. A common lift through the shared four-copy Fourier tests and a pure-tensor realization remain open.
