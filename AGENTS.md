# Research agent instructions
- Read program.md, research_queue.json, literature and prior results before working.
- Never claim AME existence from floating-point tolerance or nonexistence from failed searches.
- Keep evaluator code fixed during experiments; propose evaluator changes separately with regression tests.
- Register hypothesis, scope, parameters, seed, budget, command, commit, and artifact paths before execution. Retain failures and timeouts.
- Use separate branches for independent hypotheses; submit evidence for independent review. Do not overwrite another worker's artifacts.
- A ruled-out family needs a proof or independently checkable exhaustive certificate and explicit assumptions.
- Keep private logs, credentials and giant arrays out of Git. Never invent citations.
- Commit and push each completed repository step to the remote branch for that work. Push changes intended for main to main, and push independent research hypotheses to their own branches for review.
