# AME(11,3) autoresearch
**Status: open; no construction or universal impossibility proof established here.**

Find a pure eleven-qutrit state whose every five-site marginal equals I/243, or prove that no such state exists. There are 462 cuts and 177147 amplitudes.

## Run
```sh
python -m pip install -r requirements.txt
python -m unittest discover -s evaluator/tests
python coordinator.py next
python coordinator.py baseline
python coordinator.py evaluate candidate.npy
python evaluator/exact.py candidate.json
```
The baseline computes a necessary weight-enumerator test using exact integers. Numerical evaluation uses all cuts, never certifies existence. Exact evaluation accepts sparse Eisenstein-integer amplitude vectors up to overall normalization; it is not a universal representation of states.

Read [program.md](program.md) for the research loop, [AGENTS.md](AGENTS.md) for contributor rules, [research_queue.json](research_queue.json) for priorities, and [literature](literature/README.md) for sources. Results are append-only; unsuccessful searches do not prove impossibility.

Inspired by [Auto-research-agent](https://github.com/rohanarun/Auto-research-agent). This initial framework is a bounded, manually invoked experiment runner, not a background LLM scheduler.
