# Held-out antisymmetrizer equations for the expanded two-site witness

Start at 58428012a23ccd692cb93e259c746bfaa712551a. Replay the indexing of its 76,547-coordinate point at seed 113006. Generate 30,000 fresh six-copy qutrit antisymmetrizer occurrences at seed 113007. Compare against the exact normalized signed rows of the training sample. Audit new rows through exact substitution on the 896 shared coordinates and the full expanded point separately, using independent outward width bounds on omitted terms. Prefer a fully specified contradiction when selecting examples. Independently regenerate each selected raw network, and separately calculate any width exponent used in its certificate. An exclusion covers the specified fixed assignment.

One core, one thread, 2 GiB and 280 seconds. Reuse the frozen mirror and width helpers. No fitting.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 280s prlimit --as=2147483648 python3 -B experiments/joint-expanded-heldout-equations/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-expanded-heldout.json

Archive audit counts and exact certificates.
