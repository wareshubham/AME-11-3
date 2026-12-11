# Joint erasure–PPT lift through the two-site projections

Start at a9c17ba9104bf0dbb8078529e4d8c044f31508b2. Freeze its 123 erasure–PPT moments. Retain both split families, sampled equations, reflection signs and closures, signed swap sectors and width bounds. Add the 180 two-site projection Grams. Use seed 113006 and unchanged diagrams. Audit the starting assignment on known squared overlaps before fitting. Use six anchored LP rounds at most, each with the existing 45-second limit and the 1/50 diagonal buffer. Verify any recovered assignment on the uncentered Grams and independently replay both split families. A numerical failure is inconclusive. The 2,048 shared Fourier blocks are outside this experiment.

Use one core, one numerical thread, 1 GiB and 280 seconds. Build the helpers as in the [preceding fit](../joint-ppt-sampled-positivity/README.md). From the repository root run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 280s prlimit --as=1073741824 python3 -B experiments/joint-ppt-two-site-positivity/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-ppt-projections.json /tmp/ame-ppt-projections.json.gz

Archive the report and any exact certificate.
