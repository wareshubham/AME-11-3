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

## Additional Weyl-branch research

- The unrestricted eleven-qutrit problem is listed as open in the QIQCOP entry and the current Formal Conjectures benchmark. [QIQCOP](https://qiqc-op.com/problem/op_439ae5e7e9b3b043/), [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OpenQuantumProblems/35.lean)
- Danielsen's later length-11 classification gives maximum minimum distance 5 for trace-Hermitian self-dual additive codes over GF(9). Section VI reports the distance-6 exclusion and the exhaustive lengthening procedure for codes of distance at least 5. The earlier paper discusses the bound conditional on the classical MDS conjecture. The later classification is the basis of the [stabilizer exclusion](../proofs/stabilizer.md). [2011 classification, Section VI](https://arxiv.org/pdf/1106.2428#page=7), [2009 graph-based classification, Section 5](https://arxiv.org/abs/0801.3773)
- The public LeftToSolve brief lists AME(11,3) as open. Its notes report a sharp worst-cut purity bound for Clifford encodings of one logical qutrit and exclusions for syndrome lines and selected two-dimensional syndrome spaces of a particular graph. Treat the notes as research leads. [LeftToSolve problem brief](https://lefttosolve.com/p/OpenQuantumProblem35.ame_11_3_open/agent.txt)
- Grassl lists distance bounds 4 for rank-nine stabilizer codes on ten qutrits and a rank-three distance-five construction with a weight-one stabilizer. The [rank-three purification proof](../proofs/codeword_stabilized_purification.md) examines the broader codeword-stabilized family. [Rank-nine code table](https://www.codetables.de/QECC/QECC.php?k=2&n=10&q=9), [Rank-three construction](https://www.codetables.de/QECC/QECC.php?k=1&n=10&q=9)
- [Auto-research-agent](https://github.com/rohanarun/Auto-research-agent): workflow inspiration.
