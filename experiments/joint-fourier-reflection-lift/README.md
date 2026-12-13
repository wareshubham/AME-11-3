# Reflection and signed-sector checks on the 896-moment affine lift

Start at 3d46b9aa503e359fe50815cb81d70a88024c98fe. Pin its 896 Fourier, erasure and PPT coordinates. Keep seed 113006, all sampled equations and individual width bounds. Test compatibility with the 18,960 sampled split Grams, 284 reflection signs, 445 closures and 3,960 signed single-site sector tests. Audit the fixed entries first. If an exact fixed-entry contradiction is found, reconstruct a representative raw split, closure or signed-sector network independently. Otherwise try the archived sufficient polygon and secant LP, first without and then with signed sectors. Independently replay any rational completion. The two-site Grams remain outside this experiment.

Use one core and numerical thread, 1 GiB and 250 seconds, no new seed. Build the usual mirror and width helpers. From repository root run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 250s prlimit --as=1073741824 python3 -B experiments/joint-fourier-reflection-lift/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-fourier-reflection.json /tmp/ame-fourier-reflection.json.gz

Archive exact evidence and any numerical attempts. A sufficient-model failure alone gives no obstruction.
