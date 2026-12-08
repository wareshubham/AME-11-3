# Research protocol
1. Choose the highest-priority unresolved hypothesis; check literature and previous results for duplication.
2. Pin evaluator version and hypothesis scope. Specify falsifiable criterion and finite time/memory budget.
3. Run one bounded experiment; preserve parameters, seed, code, outputs and interruptions.
4. Evaluate independently. For construction, minimize maximum five-cut defect then mean defect; exact verification is a separate gate. For impossibility, require scoped mathematical reasoning or a verifiable exhaustive certificate.
5. Review evidence in a fresh context. Record negative results even when numerical score does not improve.
6. Keep verified incumbent; branch to a genuinely new approach. Merge only reviewed findings. Never silently change the objective.

## Acceptance
Numerical near-solutions are candidates only. Exact candidates require full normalization and all 462 marginal identities. Nonexistence claims require proof for the stated family; universal nonexistence requires coverage of every pure state. Mark literature claims pending until theorem and hypotheses have been checked.

## Initial budget
One experiment per invocation; default timeout 300 seconds. No unbounded background jobs or model calls. Carry out the selected experiment directly on main and verify any candidate certificate with a separate calculation.
