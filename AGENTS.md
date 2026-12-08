# Research agent instructions
- Work on unrestricted AME(11,3) directly as a single agent. Use bounded, low-resource runs and perform independent checks yourself. Do not dispatch work or create handover documents.
- Read program.md, research_queue.json, literature and prior results before working.
- Never claim AME existence from floating-point tolerance or nonexistence from failed searches.
- Keep evaluator code fixed during experiments; propose evaluator changes separately with regression tests.
- Register hypothesis, scope, parameters, seed, budget, command, commit, and artifact paths before execution. Retain failures and timeouts.
- Work directly on main for all research hypotheses, proofs, experiments, and formalization. Do not create separate research branches unless explicitly requested by the repository owner. Publish reproducible evidence and preserve existing artifacts.
- A ruled-out family needs a proof or independently checkable exhaustive certificate and explicit assumptions.
- Keep private logs, credentials and giant arrays out of Git. Never invent citations.
- Before starting, fetch origin and switch to main; synchronize with origin/main using git pull --ff-only. Commit each completed, checked repository step and push to origin main. If a concurrent push is rejected, fetch and reconcile incoming changes before retrying; never force-push main. Keep commits focused and retain all other workers' results. Report unresolved conflicts instead of discarding work.
