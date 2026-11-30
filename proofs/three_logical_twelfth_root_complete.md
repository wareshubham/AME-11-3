# Complete exclusion of twelfth-root logical phases

Let the input to an eleven-qutrit Clifford encoder consist of eight fixed stabilizer ancillas and an equal-magnitude pure state on three logical qutrits. If all 27 relative computational phases of the logical state are twelfth roots of unity, the output has some five-site marginal $\rho_S$ with normalized purity defect

$$
3^5\operatorname{Tr}(\rho_S^2)-1\ \ge\ \frac{2}{531441}.
$$

In particular the output cannot be AME(11,3). The result also holds after arbitrary physical local unitaries.

## Coverage of the phase family

Use logical coefficients $27^{-1/2}\omega^{f(x)}i^{h(x)}$, with $\omega=e^{2\pi i/3}$, $f:\mathbb F_3^3\to\mathbb F_3$ and $h:\mathbb F_3^3\to\mathbb Z/4$. Each twelfth root has this factorization. A common phase fixes $h(0)=0$. Ternary quadratics and affine pullbacks permute the 729 symmetric logical Weyl graphs, so the previous orbit classifications apply to $f$. The first-order modulo-two reduction, the sixth-root result, and the next-bit exclusion certificates leave exactly one possible low mask for each of ternary representatives 112 and 224. These are complex conjugate cases because the ternary representatives are negatives and $-h$ has the same low bits as $h$. Conjugation sends each graph $b=Aa$ to $b=-Aa$. [Previous coverage and conjugation](three_logical_twelfth_root_orbits.md)

Take representative 112 and the anchored low mask 64444254. Write $h=\ell+2s$, with $\ell$ fixed to this mask and $s$ the binary high mask. The Weyl numerator on ray $(a,b)$ is

$$
W_{a,b}=\sum_x \omega^{f(x)-f(x+a)+b\cdot x}
                 i^{\ell(x)-\ell(x+a)}(-1)^{s(x)+s(x+a)} .
$$

Its four integer coordinates in the basis $1,\omega,i,i\omega$ must all vanish for a zero. Their parities are independent of $s$. Graph 111 in the archived symmetric-matrix enumeration has just one ray with all four parities even, namely ray 243. A logical state blocking every graph would therefore give an exact zero on this ray.

## Exact exhaustion of the last mask

The ray translation partitions the 27 points into nine three-point cycles. Fix one high bit temporarily to zero on each cycle, choosing the origin for the cycle that contains it. The other two bits on each cycle give all four distinct relative sign patterns. For each of the $4^9$ combinations, sum the four integer coordinates above. Exact zero holds for 12,393 combinations. The eight cycles away from the origin can each be flipped as a whole without changing this ray's numerator, and these choices give every anchored lift exactly once. There are therefore $12{,}393\cdot2^8=3{,}172{,}608$ signs that could block graph 111. Testing all 729 graphs leaves zero blocking signs.

The independent checker reconstructs the symmetric matrices and the Weyl terms by pointwise exact arithmetic. It verifies the count 12,393 by convolution of nine distributions on $\mathbb Z^4$. It then sweeps all $2^{26}=67{,}108{,}864$ anchored high masks in a separate implementation using signed-coordinate masks. This confirms the 3,172,608 signs that block graph 111 and rejects them all. The audit records 24 different graphs that supply nonzero expectations on every one of their rays for at least one of the rejected masks. [Line certificate](../experiments/r05k-logical-twelfth-root-final.output.json) · [Independent sweep](../experiments/r05k-logical-twelfth-root-final.audit.json) · [Registered run](../experiments/r05k-logical-twelfth-root-final.manifest.json)

## From a logical graph to the physical defect

For a nonzero twelfth-root Weyl numerator $\alpha$, the four embeddings of $\mathbb Q(\omega,i)$ give two conjugate pairs. If $\alpha'$ represents the other pair, its integer field norm satisfies

$$
1\ \le\ |N(\alpha)|=|\alpha|^2|\alpha'|^2\ \le\ 27^2|\alpha|^2.
$$

The last bound holds because $\alpha'$ is also a sum of 27 roots of unity. Thus any nonzero logical Weyl expectation has squared modulus at least $1/27^4$ after normalization.

An all-nonzero logical Weyl graph extends with the ancilla stabilizers to a maximal isotropic group on eleven physical qutrits. The length-eleven distance classification forces a nonzero label of weight at most five in this group. The corresponding Weyl value has the modulus of its logical factor because the ancilla factor has modulus one. The Weyl basis formula for purity counts both this ray's label and its negative on a five-site set containing its support. The two terms give defect at least $2/27^4=2/531441$. [Danielsen, Section VI](https://arxiv.org/pdf/1106.2428#page=7)

The exclusion applies to the specified encoder and phase family. Unrestricted AME(11,3) remains open.

Run the independent check from the repository root.

    g++ -O3 -std=c++20 -Wall -Wextra -Werror -mpopcnt \
      experiments/verify_logical_twelfth_root_final.cpp -o /tmp/ame-twelfth-sweep-final
    python -B -S experiments/verify_logical_twelfth_root_final.py \
      experiments/r05j-logical-twelfth-root-orbits.output.jsonl.gz \
      experiments/r05k-logical-twelfth-root-final.output.json \
      /tmp/ame-twelfth-sweep-final
