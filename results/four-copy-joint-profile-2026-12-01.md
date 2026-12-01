# Exact joint profile audit of the archived four-copy witness

The integer replay covered all **340** invariant irrep profiles and all **18,651** count cells in the pinned model. Of the 285 profiles with positive mass, 284 passed and **one failed**. The other 55 profiles have zero mass. The failing profile is \((4,1,2,4)\), in the order \([4],[31],[22],[211]\). The failure excludes the pinned rational witness from the joint profile relaxation. [Registration](../experiments/four-copy-joint-profile-2026-12-01.manifest.json) · [Independent replay](../experiments/four-copy-joint-profile-2026-12-01/independent-verification.json)

For this profile, the invariant projector has rank 40 and the measurement has 17 exchange orbits. A direction normalized to maximum absolute entry one gives the exact quadratic form \(-88133/2339280\). A separate standard-library replay evaluated the direction against the original integer Gram and archived probabilities. It also checked a rational linear inequality on the 17 orbit masses that separates this witness. [Direction and exact linear cut](../experiments/four-copy-joint-profile-2026-12-01/rational-cuts.json)

## Exact range calculation

For the centered profile Gram \(C=(1-1/r)(G-\tau\tau^{\mathsf T}/r)\) and the probability offset \(w=q-\tau/r\), the inequality is \(C-ww^{\mathsf T}\succeq 0\). Since \(C\) is positive semidefinite, the test is equivalent to \(w\) lying in its range and a solution of \(Cz=w\) satisfying \(w^{\mathsf T}z\le1\). If the range condition fails, a null direction paired nontrivially with \(w\) gives a negative form. Otherwise, when \(w^{\mathsf T}z>1\), the direction \(z\) gives the negative form. The integer verifier clears denominators before exact row reduction and checks the resulting direction using the original data. [Range verifier](../handovers/four-copy-joint-profile/verify.py) · [Direct direction replay](../handovers/four-copy-joint-profile/replay_direction.py)

For a violating direction oriented to give \(a=u^{\mathsf T}w>0\), write \(d=u^{\mathsf T}Cu\). Then \(0\le d<a^2\), so \((a+d/a)/2\) is a rational upper bound on \(\sqrt d\) strictly below \(a\). This gives a valid linear bound on \(u^{\mathsf T}q\). Multiplying by the profile mass gives the archived homogeneous inequality on the detailed masses.

## Supplementary Haar audit

The same witness has \(\mathbb E Y_6^4\approx1.017197443\), above the necessary upper bound \(1.003193106\). It also violates the seven-site fourth-moment increment lower bound. These are separate exact exclusions of the same witness. The unrestricted AME(11,3) question remains open. [Haar audit](../experiments/four-copy-joint-profile-2026-12-01/supplementary-haar.json) · [Haar derivation](../proofs/four-copy-conditional-moment.md)

## Run record

The frozen Python checker passed all 32 verdicts it recorded. It was stopped after 1,191.689 seconds to switch to the exact integer test on the same input. The integer replay matched those verdicts, completed the full audit in 30.991 seconds, and used 95,252 KiB peak RSS. An earlier launcher invocation stopped before creating a process because of CRLF endings. The corrected launch used the unchanged LF Git blob. [Partial log](../experiments/four-copy-joint-profile-2026-12-01/result.jsonl) · [Interruption record](../experiments/four-copy-joint-profile-2026-12-01/interruption.txt) · [Launcher record](../experiments/four-copy-joint-profile-2026-12-01/launch-retry.txt) · [Replay environment](../experiments/four-copy-joint-profile-2026-12-01/replay-manifest.txt)
