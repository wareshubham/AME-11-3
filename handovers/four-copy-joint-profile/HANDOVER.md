# Local job — joint probability test in each four-copy profile

After the already registered projection-cap run, test the distinct coupling inequality in the last paragraph of proofs/four_copy_profile_effects.md on research commit 76a9fe1. The direction ranges over every outcome in a profile. One conditional density matrix must give all its probabilities. The prior coordinate bounds on individual outcomes alone do not impose this matrix inequality.

Check main and research branches for a later registration or result before claiming. From a checkout containing this handover, use a fresh temporary checkout of the pinned research revision and the Python standard library. One process, at most 8 GiB address space, one hour wall time. Retain incomplete logs and actual return code. The program checks a two-outcome pure state, a mixed state and a deliberately invalid assignment before reading the archived witness.

```bash
set -eu
script=$(realpath handovers/four-copy-joint-profile/check.py)
job=$(mktemp -d)
echo "$job"
git rev-parse HEAD > "$job/handover-commit.txt"
git fetch origin ame-11-3-four-copy-profile-effects
git worktree add --detach "$job/source" 76a9fe1
cd "$job/source"
{ git rev-parse HEAD; python3 --version; sha256sum "$script" certificates/four_copy_profile_gram_sdp.json.gz; } > "$job/manifest.txt"
rc=0
PYTHONPATH="$PWD/experiments" timeout -k 15s 3600s prlimit --as=8589934592 \
  python3 -uBS "$script" certificates/four_copy_profile_gram_sdp.json.gz > "$job/result.jsonl" 2> "$job/stderr.log" || rc=$?
echo "$rc" > "$job/exit-code.txt"
```

Return the manifest, counts and result to main. For any failure, recover a rational direction with negative quadratic form and independently evaluate it using the original integer Gram and archived probabilities. A verified violation excludes this witness only. A complete pass verifies this necessary inequality for this witness only. A partial pass cannot certify all 340 profiles.
