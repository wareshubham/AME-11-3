# AME(11,3) Lean research

A Lean 4 package for the eleven-qutrit AME constraints and exact certificates.
The project uses Lean and Mathlib `v4.33.1`, with Mathlib pinned to
`0df444a360eaa60ab8c11dca51a86af692955474` in the Lake manifest.

## Check

From this directory, run:

```sh
lake exe cache get
bash check.sh
```

The check builds the package, scans its proof source, and audits the standard
Lean axiom dependencies of the declared results. All finite certificates are
evaluated by the kernel. The imported Golay certificate is split into batches
to reduce peak memory consumption.

If the pinned Mathlib client's default cache host is unavailable, its
supported override can use the current Mathlib cache endpoint:

```sh
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4-master lake exe cache get
```

## Proofs and sources

The package uses the problem 35 state and marginal definitions and prior
max-modulus and Golay proofs from Ansh Mishra's repository. The `AME113`
sources are pinned to `ae6b472`. Changes to those sources here narrow some
imports, preserve the original license notices, and batch two expensive
certificate checks. Mishra's MIT notice and the Formal Conjectures Apache
license are included. [Prior Lean source](https://github.com/anshM123/AME-11-3/tree/ae6b47252c971a08b00f907541316b7dc4959622/lean)

New declarations live under `AME113Results`. [Theorem status and scope](../proofs/lean-results.md) ·
[Priority audit](../literature/lean-results-priority.md)
