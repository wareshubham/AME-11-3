# Expanded split lift through the signed sectors

Start at a66a9d99755ed1b0df22df86b0128add9eb30f58. Preserve all 896 shared Fourier, erasure and PPT moments. Join the 3,960 sampled signed-sector determinants to the expanded split witness. Diagnose the old point after filling its newly needed coordinates with zero. Use the buffered sampled polygon and expanded split box with the archived signed secants, one 45-second LP, and equation-only rational recovery. Replay the expanded and ordinary split families, sampled equations, magnitude bounds and signed determinants using the independent raw networks. Two-site projections are outside this run. Numerical failures are inconclusive.

Seed 113006, one core, one numerical thread, 2 GiB and 285 seconds.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 285s prlimit --as=2147483648 python3 -B experiments/joint-expanded-split-signed-sectors/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-expanded-signed.json /tmp/ame-expanded-signed.json.gz

Archive exact recovery or bounded diagnostics.

## Bounded outcome

The signed-sector model needs 43 additional coordinates, for a total of 76,487. Filling those coordinates with zero in the preceding expanded witness gives 110 positive-sector and 21 negative-sector failures in the four-copy class. The raw replay reproduces those counts. This audit concerns that zero-filled instance.

The buffered LP reached its cap. All three exact recovery attempts satisfied the sampled equations, width bounds, reflection and split checks. Each still failed six four-copy negative-sector determinants. No exact joint witness resulted. Feasibility of the combined constraints remains open. [Exact recovery diagnostics](result.json)

The fit reuses Shub Ware's [signed-sector construction](../joint-single-site-sectors/README.md) and the [buffered expanded split lift](../joint-expanded-split-buffered-recovery/README.md). Append `--verify` to replay the archived baseline diagnostics without the optimizer.
