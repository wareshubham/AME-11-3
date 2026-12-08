# Does an absolutely maximally entangled state of eleven qutrits exist?

Can eleven distinguishable three-level quantum systems be in a **pure state** such that **every group of five** has a maximally mixed joint state? An observer with access to any such group would obtain exactly the measurement statistics of the uniform mixture on its $3^5$ basis states, for every joint measurement on that group.

## Exact statement

Label the sites $L=\{1,\ldots,11\}$ and let $\mathcal H=(\mathbb C^3)^{\otimes 11}$. For a unit vector $\psi\in\mathcal H$ and $S\subseteq L$, write $\rho_S(\psi)=\operatorname{Tr}_{L\setminus S}(|\psi\rangle\langle\psi|)$ for the state obtained by tracing out the sites outside $S$. Write $I_S$ for the identity on the $3^{|S|}$-dimensional space of the retained sites. The AME(11,3) existence question asks whether the following proposition is true.

$$
\exists\,\psi\in\mathcal H,\quad
\|\psi\|_2=1 \quad\text{and}\quad
\forall S\subseteq L\ \text{with }|S|=5,\quad
\rho_S(\psi)=\frac{I_S}{243}.
$$

The same $\psi$ occurs in all $\binom{11}{5}=462$ identities. Global purity matters here. The mixed state $I_L/3^{11}$ has every specified marginal, but its global rank is $3^{11}$ and the question requires rank one.

The $3^{11}=177147$ amplitudes of $\psi$ may be arbitrary complex numbers subject to the equations above. The definition prescribes no support, pattern of phases, stabilizer structure, or permutation symmetry. Multiplying $\psi$ by a global phase leaves its density operator unchanged. Independent unitary changes of basis on the sites and relabelings of the sites preserve the AME condition.

## Why five sites suffice

Every bipartition of eleven sites has a smaller side of at most five sites. Given any $T$ with $1\le |T|<5$, choose a five-site $S$ containing $T$. Tracing out $S\setminus T$ from $I_S/3^5$ gives $I_T/3^{|T|}$. Thus the displayed proposition is equivalent to requiring a maximally mixed reduction on the smaller side of every bipartition.

Across a five-versus-six cut, the Schmidt decomposition of a pure state gives both reductions the same nonzero eigenvalues. The five-site condition requires exactly $243$ nonzero Schmidt coefficients, each $1/\sqrt{243}$. The six-site reduction therefore has eigenvalue $1/243$ on a $243$-dimensional subspace and eigenvalue zero on the remaining $729-243=486$ dimensions.

## What each matrix identity requires

Fix a product basis and write $c_x=\langle x|\psi\rangle$ for each ternary string $x$ of length eleven. For a given $S$, let $a,b$ label configurations on $S$ and $z$ a configuration on its complement. Write $c_{a,z}$ for the amplitude of the full string with those restrictions. The equation on this cut reads

$$
\sum_{z\in\{0,1,2\}^{6}} c_{a,z}\,\overline{c_{b,z}}
= \frac{\delta_{ab}}{243}
\qquad\text{for every }a,b\in\{0,1,2\}^{5},
$$

where $\delta_{ab}$ is one for $a=b$ and zero otherwise. Equivalently, the $243\times729$ matrix $M_S=(c_{a,z})$ must satisfy $M_S M_S^\dagger=I_{243}/243$. All $462$ matrices are reshapes of the same amplitude tensor.

The diagonal equations give uniform five-site outcome probabilities in the chosen basis. The off-diagonal equations require distinct rows to be orthogonal. For example, the product state with every site in $(|0\rangle+|1\rangle+|2\rangle)/\sqrt3$ gives uniform outcomes on every five-site subset in this basis. Its rows are identical, so their off-diagonal inner products are $1/243$ where the definition requires zero.

## What would settle the question

An affirmative answer proves that a normalized pure state satisfying all the identities exists. Numerical agreement within a tolerance leaves exact equality undecided. A negative answer proves that **every** normalized pure state has **at least one** five-site subset whose reduction differs from $I_S/243$. The failing subset may depend on the state. An exclusion proved under additional assumptions applies only to the states satisfying those assumptions.

The repository records unrestricted existence as open. Its Lean proposition is `OpenQuantumProblem35.ExistsAME 11 3`, where permuting sites to the front expresses the quantifier over subsets. [Lean definitions](lean/AME113/Defs.lean) · [Literature audit and public problem listing](literature/README.md#ame113-audit)
