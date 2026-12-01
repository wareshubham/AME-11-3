# Harmonic screen with stronger projection caps

The experiment computed **2,168 strictly tighter orbit caps** among 10,282 detailed cells. A separate fixed-word recurrence and character calculation reproduced the original traces and every new cap, including the same digest and 2,927 active caps. [Projection derivation](../proofs/four-copy-projection-overlaps.md) · [Independent cap audit](../experiments/four-copy-harmonic-projection-caps-2026-11-30/independent-projection-caps.json)

The resumed aggregate solve used all 876 existing covariance cuts and four exact lift cuts. Its exact row basis reduced 864 equations to 391. HiGHS reported a numerical optimum after 18.28 seconds. The 669-cell reconstruction satisfied the equality rows and violated the existing six-site upper bound on \(F_6\) by approximately \(4.56\times10^{-13}\). Independent rational replay confirmed this was its only violated linear row. The run rejected the reconstruction before a new detailed lift solve. Search wall time was 43.717 seconds and peak RSS was 191,732 KiB. [Registration](../experiments/four-copy-harmonic-projection-caps-2026-11-30.manifest.json) · [Search log](../experiments/four-copy-harmonic-projection-caps-2026-11-30/search.log.gz) · [Reconstruction and exact audit](../experiments/four-copy-harmonic-projection-caps-2026-11-30/independent-verification.json)

## Stronger six-site bounds

The supplementary audit derived tighter inequalities from one-site Haar moments and the vanishing conditional means of \(Y_6-1\) on each of its six sites. The exact six-site interval is approximately \([1.002712070,\ 1.003193106]\) for \(\mathbb E Y_6^4\). It rejects every previously recovered aggregate law. The third law violates the lower bound. The first, second, and fourth laws violate the upper bound. The rejected sixth-round reconstruction also violates the new upper bound. These inequalities were derived after the frozen search. Feasibility of the strengthened relaxation and unrestricted AME(11,3) existence remain open. [Haar moment derivation](../proofs/four-copy-conditional-moment.md)

With the pinned Python dependencies, both independent checks can be run from the repository root.

```bash
python3 -B experiments/verify_four_copy_projection_caps.py \
  experiments/four-copy-harmonic-projection-caps-2026-11-30/result.json
python3 -B experiments/verify_four_copy_harmonic_lift.py \
  experiments/four-copy-harmonic-projection-caps-2026-11-30/result.json --conditional-moments
```
