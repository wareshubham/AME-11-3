# Local four-copy contraction search for AME(11,3)

The search returned `consistent_in_tested_system`. It generated 49,451 normalized backgrounds before orbit deduplication. The 2,042 distinct backgrounds gave 201 independent rational equations and no contradiction. The run produced no state. The existence of an unrestricted AME(11,3) state remains unresolved. [Result JSON](../experiments/four-copy-contractions-local-2026-11-30/result.json)

Each background was a multiset of ten permutations from \(S_4\), with at most four distinct permutations. The equation for each background sums over the remaining site's permutation with its sign and uses AME marginal flatness to reduce diagrams that share at least six sites between a ket and a bra. The support limit bounds the backgrounds enumerated while the amplitudes of the hypothetical state remain unrestricted. [Search handover](https://github.com/wareshubham/AME-11-3/blob/a44e2b9744ee46a586d9f2107985c520ec8a333a/handovers/four-copy-contractions/HANDOVER.md)

## Verification

- Direct rational tensor checks passed for AME(3,2) and AME(4,3). The four-qubit control returned a single signed background with constant −3/16, which the bundled verifier replayed exactly. [Control log](../experiments/four-copy-contractions-local-2026-11-30/controls.log) · [Four-qubit certificate](../experiments/four-copy-contractions-local-2026-11-30/four-qubit.json)
- A separate standard-library replay enumerated multiplicities by cut positions, constructed orbit representatives by conjugating each normalized background, and reduced the diagrams without importing the handover evaluator. Rational elimination with the opposite variable order reproduced rank 1 for the 21-background pilot and rank 201 for the 2,042-background search. A back-substituted rational assignment satisfied every generated row in each system. The replay also recovered −3/16 from the four-qubit background.

## Run record

- Input commit `0bf35a1425fcce206468d3c78e326152a3277730`. Registration commit `11141c52b2e1e658d460af6f88bbe9d1add4682d`. The run manifest records the input hashes and Python version. [Registration](../experiments/four-copy-contractions-local-2026-11-30.manifest.json) · [Run manifest](../experiments/four-copy-contractions-local-2026-11-30/manifest.txt)
- The search exited with status zero in 2.658 seconds and peaked at 60,944 KiB RSS. The independent high-memory amplitude search was active on the same WSL guest at preflight. [Search progress](../experiments/four-copy-contractions-local-2026-11-30/search.log) · [Resource report](../experiments/four-copy-contractions-local-2026-11-30/resources.txt) · [Exit code](../experiments/four-copy-contractions-local-2026-11-30/exit-code.txt)
