# Reflection Gram constraints for six-copy contraction diagrams

The [bounded six-copy assignment](../experiments/six-copy-order-bounds/README.md) satisfies bounds on each contraction separately. Factorizing a diagram across a set of vertices gives constraints between its value and the values of two other diagrams, using the same terminal coordinates when they are available.

Let \(G\) be a permutation contraction with \(k\) ket and \(k\) bra vertices. At each site the wires form a matching from the kets to the bras. Split its vertices into two nonempty groups \(A,B\), with at most six vertices in each group. Perform all internal contractions of each group, leaving its wire values across the cut open. The original diagram is the bilinear pairing of the resulting arrays, or the Hermitian inner product after conjugating one array.

For group \(A\), construct \(D_A\) by taking a conjugate copy of its partially contracted diagram and gluing the two arrays along the open wires. Its value is the squared norm of the array. At each site, an internal edge appears once in each half of the doubled diagram. An edge that crossed the original cut becomes a wire between its vertex and its conjugate. Thus \(D_A\) is a permutation diagram with \(|A|\) ket and \(|A|\) bra copies. Define \(D_B\) similarly. This gives the necessary block
\[
 \begin{pmatrix}
 f(D_A)&f(G)\\
 \overline{f(G)}&f(D_B)
 \end{pmatrix}\succeq0 .
\]
Taking real parts and averaging over site relabelings preserves this positivity. In particular, the sign of each doubled coordinate is constrained independently of the other entries. The fixed Schmidt reductions in the existing evaluator can be applied to each of these three diagrams. All coefficients remain exact.

## Registered bounded audit

Use the rational order-bound assignment and its original row generator at the revisions containing blobs 110a2f1668a5b67b887a9f4b8f7c14f8b56b0982 for the assignment and the same main snapshot for the evaluator. Reconstruct the terminal order by the registered 30,000 backgrounds with seed 113006. For the first 20 sorted nonzero coordinates at each copy count, enumerate the splits with both parts of size at most six. Test signs of available doubled coordinates and the determinant whenever both doubled coordinates are available. Do not assign values to unlisted terminal diagrams; zero is available only for a coordinate listed in the original terminal order and omitted by the sparse assignment. Use one process, one numerical-library thread, exact fraction checks, a 240-second wall limit and 1 GiB address-space cap. Retain counts and the first exact diagnostic. This is an audit of one rational assignment, not a solve over the strengthened model.

## Exact audit result

The replacement rational assignment fails the reflection constraints. The audit used 20 nonzero terminal coordinates at each copy count from three through six. It examined 18,960 splits, with 37,068 available diagonal sign checks and 18,160 available determinants. It found 1,402 negative diagonal occurrences and 1,411 negative determinants. Occurrences are counted per split and can share a doubled diagram.

The first failure is already a squared norm. Start with the three-copy permutation word containing five copies of \(012\), five of \(120\), and one of \(201\), written as ket-to-bra image tuples. Isolate ket zero on one side and put the other five vertices on the other. That side's doubled diagram has five copies of \(34201\), five of \(42130\), and one of \(23014\). These raw tuples follow directly by gluing matching open wires. No pair has six or more parallel edges, so the pure-state Schmidt reduction does not introduce a scalar factor. The canonical terminal coordinate is
\[
 (5,(0,0,0,0,0,33,33,33,33,33,52)).
\]
Its exact assigned value is \(-250001/5230176601500000\). A separate calculation constructed the three raw image tuples directly and checked the same canonical coordinate with exponent zero. The isolated ket's doubled norm is one.

The following verifies the signed value with the original count generator and assignment blobs. Put the pinned source at `search.py` on the Python path and use the archived `assignment.json.gz`.

```python
from fractions import Fraction
from itertools import islice
import gzip, json
from search import backgrounds, relation

keys = sorted(set().union(*(relation(bg, base)
                           for bg, base in islice(backgrounds(113006), 30000))) - {()})
key = (5, (0,0,0,0,0,33,33,33,33,33,52))
assert len(keys) == 64293
with gzip.open("assignment.json.gz", "rt") as source:
    weights = {i: Fraction(x) for i, x in json.load(source)}
assert weights[keys.index(key)] == Fraction(-250001, 5230176601500000)
```

The row-generator blob was 7a8a8d3c1c0d7411c46a981d49c145ce4d02bba8. This contradiction applies to the archived assignment, which passed the individual magnitude bounds. It leaves feasibility of the augmented contraction model open.
