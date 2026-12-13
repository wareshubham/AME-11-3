# Reflection and signed-sector checks on the 896-moment affine lift

Start at 3d46b9aa503e359fe50815cb81d70a88024c98fe. Pin its 896 Fourier, erasure and PPT coordinates. Keep seed 113006, all sampled equations and individual width bounds. Test compatibility with the 18,960 sampled split Grams, 284 reflection signs, 445 closures and 3,960 signed single-site sector tests. Audit the fixed entries first. If an exact fixed-entry contradiction is found, reconstruct a representative raw split, closure or signed-sector network independently. Otherwise try the archived sufficient polygon and secant LP, first without and then with signed sectors. Independently replay any rational completion. The two-site Grams remain outside this experiment.

Use one core and numerical thread, 1 GiB and 250 seconds, no new seed. Build the usual mirror and width helpers. From repository root run:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 250s prlimit --as=1073741824 python3 -B experiments/joint-fourier-reflection-lift/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-fourier-reflection.json /tmp/ame-fourier-reflection.json.gz

Archive exact evidence and any numerical attempts. A sufficient-model failure alone gives no obstruction.

## Exact obstruction

The fixed 896-moment witness violates four sampled split constraints, two reflection closures and 13 antisymmetric swap-sector tests. All entries in these failures are among the frozen moments or exact constants. Thus the obstruction survives every choice of the remaining coordinates, including the freedom to change the existing sampled-equation completion. No LP stage was needed. [Exact failures and raw diagrams](result.json)

The four split constraints have equal diagonals and zero diagonal splice exponents. Each supplies the two necessary affine inequalities d+g≥0 and d−g≥0. The archived witness violates d−g in all four cases. The first exact slack is -7409117/177147000000000. The independent replay rebuilt both doubled networks with the raw cut [0,1,4,5].

The two failed closure constraints give direct lower bounds d≥3^(-13) and d≥3^(-14) from closed identity diagrams. Both closures independently reduce with splice exponent three and seven or eight identity pairs. The independent raw swap replay reproduces all 13 failed sector counts. Its first antisymmetric determinant is -56548363086591904969/70607384120250000000000000000.

The construction and replays reuse Shub Ware's [reflection work](../six-copy-reflection/README.md), [sampled split cones](../six-copy-split-cones/README.md) and [signed-sector work](../joint-single-site-sectors/README.md). Re-running the command regenerates the exact fixed-entry certificate without invoking an optimizer. The joint model with the implicated moments free remains open.
