# Expanded split lift at the latest shared point

Start at 729c6319b8528b9afd9f80a20caf82da2d0b5dec. Pin its 896 shared moments. Join all 126,422 split occurrences centered on those moments to the 30,000 sampled equations, ordinary sampled split Grams, reflection signs and closures, and width bounds. First check outward width envelopes, tightened by every pinned-center split. Independently replay an exact obstruction if present. Otherwise try the archived sufficient-box and polygon fitters, each with at most 45 solver seconds. Replay any completion on the raw networks, including all shared-center splits. Signed sectors and two-site tests are outside this run.

Seed 113006, one core, one numerical thread, 2 GiB and 285 seconds. Reuse the archived mirror and width helpers.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 285s prlimit --as=2147483648 python3 -B experiments/joint-fourier-expanded-split-lift/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-expanded-split-lift.json /tmp/ame-expanded-split-lift.json.gz

Archive the report and any exact rational completion. A sufficient-fit failure leaves feasibility open.

## Bounded outcome

The exact outward audit tightened 11,881 diagonal lower bounds across the 76,444-coordinate model. Every individual sampled equation interval still contains zero. These intervals test equations one at a time and leave joint feasibility unresolved.

The sufficient box LP returned a numerical optimum. Exact recovery failed 557 Gram checks at each of the three active-set tolerances. The first direct expanded polygon attempt stopped when HiGHS exhausted the address-space budget. To recover within the budget, the final runner preserves the expanded splits through their sufficient box bounds and applies the polygon to the ordinary sampled cones. That LP returned a numerical optimum, but all three rational recovery attempts produced inconsistent active sets. The archived [diagnostics](result.json) retain the interruption and recovery results. The combined model remains undecided.

Append `--verify` and use the archived result path to replay the outward audit without a solver. The audit uses Shub Ware's [split networks](../six-copy-split-cones/README.md) and the [earlier outward envelope](../joint-supported-full-positivity/README.md).
