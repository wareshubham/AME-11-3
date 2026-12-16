# Joint two-site and expanded split recovery

Start at 4c8eadf683e45e372b327da63a20897138a84192. Keep the 896 shared values pinned and preserve all expanded and ordinary splits, reflection conditions, signed sectors, sampled rows, and widths. Add the 180 two-site projection Grams. Use exact audits of the preceding point, buffered linear supports for failed projections with the archived 1/50 relative diagonal padding, and the established cushion on the previously failing sector. Use at most five 45-second LP calls, anchored on the last rational projection coordinates with scaled L1 distance, and maximize the existing capped buffer with weight 1000000. Recover rational coordinates through the sampled equations. Independently replay all original Gram conditions on raw networks. Numerical failure is inconclusive.

Seed 113006, one core, one thread, 2 GiB and 295 seconds.

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 295s prlimit --as=2147483648 python3 -B experiments/joint-expanded-split-two-site/run.py /tmp/ame-two-lift-mirrors /tmp/ame-two-lift-widths /tmp/ame-expanded-two.json /tmp/ame-expanded-two.json.gz

Archive bounded diagnostics and any exact witness.
