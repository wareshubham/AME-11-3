# Direct six-copy contradiction test

The bounded search at input revision `a44e2b9` generated 30,000 exact equations using seed 113006 with a single CPU thread and a 1 GiB address-space cap. A nonzero constant in their span would contradict the unrestricted AME conditions. The search produced 5,940 nonzero equations, including 1,810 with a constant term. Its exact elimination found 4,357 pivots and returned no certificate. The tensor controls passed, including the known four-qubit contradiction. The registration, raw counters and resource measurements accompany this report.

## Replay protocol

Using the same generated equations, solve with the opposite pivot order, set free coordinates to zero, set the constant coordinate to one, and verify all 30,000 equations by exact substitution. Check the nonzero-row count and rank against result.json. This checks the elimination independently and shares the diagram generator. Use a single thread, a 1 GiB address-space cap and 120 seconds from the repository root.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 timeout 120s prlimit --as=1073741824 python3 -B experiments/six-copy-contractions-2026-12-08/replay.py

Save stdout in replay.json. A rational assignment concerns only these sampled linear equations. Establishing an AME state requires a physical tensor satisfying all 462 five-site marginal identities.

The replay verified rank 4,357 and zero residuals over the rationals in all 30,000 substitutions with constant coordinate one. Thus this particular system admits a rational assignment. No linear combination of its rows can give a nonzero constant. The unrestricted existence question remains open. [Replay output](replay.json)
