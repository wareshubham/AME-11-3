# Free nested moments with both erasure Grams

Test whether the two six-copy erasure Grams can hold simultaneously with the 288 nested spectral matrices and scalar tests. Use the 105 keyed moment coordinates and unchanged tensor-order bounds at input revision e030fc1820e800f7fb26c8ae4cc24bf5d4bb3a0f. Keep the previous cubic–quartic full-support tests and both fractional-mass spectral endpoints at degrees three and five.

Use an affine Gram with the identity and X³ as separate vectors, so its Schur complement is the centered Gram in the proofs. Include the child-square model on one side of each (a,5) cut and the previous ten-site aggregate on the balanced (5,5) cut. First allow all moments except the 27 pinned in the earlier nested fit to vary. Release those pins if that run yields no exact witness. A rational vector passes only if every necessary matrix and bound is tested in exact arithmetic. Verify the added matrices separately using the archived centered formulas and verify the old matrix blocks using exact characteristic polynomials.

Use Clarabel 0.11.1 only for proposals, one CPU thread, 1 GiB address space, 240 seconds total and no new random seed. Numerical failure has no unrestricted consequence. An exact witness establishes feasibility of this finite projected model. The full 65,099-coordinate lift and a common tensor remain separate questions.

From the repository root run:

    c++ -std=c++17 -O2 experiments/six-copy-order-bounds/widths.cpp -o /tmp/ame-free-erasure-widths
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 240s prlimit --as=1073741824 python3 -B experiments/free-erasure-grams/run.py /tmp/ame-free-erasure-widths /tmp/ame-free-erasure.json

Archive the command outcome and any exact keyed witness in experiments/free-erasure-grams/result.json.

## Verified outcome

With the 27 inherited values pinned, the numerical run returned a negative optimized margin. This pinned result has no exact infeasibility certificate. With those pins released, the search recovered a rational point on all 105 coordinates. The solver-free replay checked 360 nested and scalar blocks by exact characteristic polynomials, all 105 tensor-order bounds, all five full-support cubic–quartic inequalities and all 36 fractional-mass endpoints. It also independently checked 124 principal minors of the four child-square Grams and 15 for the balanced ten-erasure Gram. [Exact witness and solver log](result.json)

The nested model, original proposal procedure and pinned point come from Shub Ware's [nested spectral experiment](../nested-partial-transpose/README.md). The new constraints use the [collective erasure](../../proofs/collective-erasure-moment-gram.md) and [erased child-square](../../proofs/erased-child-square-gram.md) derivations. This establishes consistency of the tested finite conditions with free moments. Compatibility with the full contraction assignment and realization by a pure AME tensor remain open.

The initial script invocation stopped at a mismatched parenthesis before reaching the solver. The corrected invocation ran both fits. To replay the archived certificate with no optimization, append `--verify` to the command and replace the output path with `experiments/free-erasure-grams/result.json`.
