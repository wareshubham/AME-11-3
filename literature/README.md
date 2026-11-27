# Literature audit
- [QIQCOP unresolved AME parameters](https://qiqc-op.com/problem/op_439ae5e7e9b3b043/): problem listing.
- [Danielsen, graph-based classification](https://arxiv.org/abs/0801.3773): graph/stabilizer correspondence and MDS bounds.
- [Hermitian self-dual additive codes over GF(9)](https://www.codetables.de/larsed/gf9selfdual.pdf): length-11 optimal-code classification; verify exact theorem and scope before marking ruled out.
- [Auto-research-agent](https://github.com/rohanarun/Auto-research-agent): workflow inspiration.

## AME(11,3) audit

- The QIQCOP listing includes the unrestricted case among its open parameters.
  [Unclassified existence parameters](https://qiqc-op.com/problem/op_439ae5e7e9b3b043/)
- Danielsen's length-11 extension classification gives optimal distance 5
  for Hermitian trace-self-dual additive GF(9) codes. The stabilizer and
  minimal-support consequences are derived in the scoped proof note.
  [Danielsen, Section VI](https://arxiv.org/abs/1106.2428)
- The two-copy shadow experiment uses the generalized shadow inequalities
  and the equivalent weight-enumerator transform. The four-qubit
  all-antisymmetric coefficient gives a negative control from this
  framework. The seven-qubit nonexistence theorem uses additional
  marginal identities and serves as a scope check for these inequalities.
  [Shadow bounds and transform](https://arxiv.org/abs/1708.06298) ·
  [Seven-qubit nonexistence proof](https://arxiv.org/abs/1608.06228)
