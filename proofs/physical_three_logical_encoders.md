# Exclusion of an anchored family of three-logical-qutrit encoders

**Result.** Let \(G\) be the ternary graph matrix \(W_{11,0}\) from Section VI of Danielsen's classification, in the site order recorded in the [certificate](../certificates/physical_three_logical_encoders.json). Let \(T\) be the plane spanned by the two ternary strings \(11200101100\) and \(11200110121\). For each three-dimensional syndrome space \(H\supset T\), no state in the span of \(\{Z^s|G\rangle:s\in H\}\) is AME(11,3). This covers all 9,841 such spaces and arbitrary complex amplitudes in each space. Affine translates of \(H\) and physical local-unitary images give the same exclusion, since a syndrome translation acts by a product of local \(Z\) operators. [Graph source](https://arxiv.org/abs/1106.2428) · [Published syndrome directions](https://lefttosolve.com/p/OpenQuantumProblem35.ame_11_3_open/agent.txt)

## Forced zeros from the physical cuts

Fix the two anchor generators as the first two basis columns of \(H\). The third is the canonical representative \(g\) of a projective ray in the nine-dimensional quotient \(\mathbb F_3^{11}/T\). To choose a complement, set the two pivot coordinates of the anchor matrix to zero. There are \((3^9-1)/2=9{,}841\) distinct choices and each represents a different three-dimensional extension.

The ancilla stabilizer labels are \(S=\{(x,Gx):x\in H^\perp\}\). A Weyl in \(S^\perp\) has physical label \((x,Gx+H t)\), with \(t\in\mathbb F_3^3\), and has logical label represented by \((t,H^{\mathsf T}x)\). The overall sign convention on the logical symplectic form has no effect on orthogonality. Two physical labels have the same logical label exactly when their difference lies in \(S\). Consequently they have equal squared expectation on the encoded subspace.

For a cut on sites \(A\), write \(B=A^c\). The condition for support in \(A\) is \(x_B=0\) and
\[
G_{B,A}x_A+H_Bt=0.
\]
If \(|A|=5\), every nonidentity physical label satisfying these equations must have zero expectation. A nonzero stabilizer on \(A\) would itself give an immediate contradiction. Otherwise, each nonzero logical ray represented among the cut solutions is forced zero.

For \(|B|=6\) complementary to a five-site cut, pure-state equality of complementary purities gives \(3^6\operatorname{Tr}(\rho_B^2)=3\). This equals the sum of the squared expectations of all Weyls supported in \(B\). The stabilizers in \(S\cap V_B\) already contribute \(3^{\dim(S\cap V_B)}\), including the identity. Thus dimension at least two is impossible. At dimension one the stabilizers consume the full budget, so each logical ray represented by a remaining Weyl supported in \(B\) is forced zero.

## Exact checks on the remaining logical rays

Let \(D\) be the set of logical rays which have no forced zero after the cut checks. The [pure three-qutrit Weyl identities](three_logical_qutrits.md) yield two tests used in the sweep.

- For each ray \(v\), \(\sum_{r\perp v,\,r\ne v}t_r=4+8t_v\). Because \(0\le t_r\le1\) and \(t_r=0\) off \(D\), \(D\) must contain at least four distinct rays in that sum. This excludes **8,974** spaces.
- For each logical ray \(v\), consider the four-dimensional symplectic quotient \(v^\perp/v\). A projective quotient ray is represented by three projective rays of \(v^\perp\), given by \(w,w+v,w-v\) after choosing suitable representatives. If all three are forced zero, Fourier inversion gives zero expectation in every occupied sector of the \(v\) measurement. Every conditional pure two-qutrit state has a full commuting plane by the [two-qutrit theorem](two_logical_qutrits_joint_caps.md). Hence for each \(v\), some plane of its quotient must have an allowed lift in each of its four directions. The remaining **867** spaces fail this condition.

The [exact verifier](../experiments/physical_three_logical_encoders.py) recomputes the cut masks in two ways. The first uses row reduction over \(\mathbb F_3\). The second enumerates every \(x_A\) on the cut and directly matches exterior syndromes. Their full masks agree bit for bit, and neither leaves a surviving extension. The [Lean module](../formalization/Ame11_3/ThreeLogicalWeyl.lean) checks the perpendicular count implication and the conditional Fourier contradiction. The graph sweep itself is a standalone finite computation.

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 \
  python experiments/physical_three_logical_encoders.py \
  certificates/physical_three_logical_encoders.json --verify
```

This result is specific to the graph and anchor plane above. Three-logical-qutrit encoders outside this family and unrestricted AME(11,3) remain open.
