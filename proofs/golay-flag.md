# One-site ternary Golay line extensions cannot support AME(11,3)

Let \(G\) be the ternary \([11,6,5]\) Golay code and \(e_i\) be the unit vector at physical site \(i\). No AME(11,3) state can have its support in an affine translate of \(G+\langle e_i\rangle\) in a product basis. This excludes three collinear Golay cosets when their short representative has weight one. The amplitudes may be arbitrary complex numbers and may vanish within the allowed set.

## Conditional one-qutrit projectors

A product of coordinate translations removes the affine shift. Delete site \(i\) from \(G\), giving the punctured code \(P\subset\mathbb F_3^{10}\). The puncture is injective by minimum distance five. The support constraint is now exactly \(\mathbb F_3\times P\), with the first factor assigned to site \(i\). Write the state as
\[
|\psi\rangle=\sum_{y\in P}|v_y\rangle\otimes |y\rangle,\qquad v_y\in\mathbb C^3.
\]

The [exact character calculation](../experiments/golay-flag-characters.output.json) finds that phase labels of weight at most five on the ten sites represent all 729 characters of \(P\). Labels of weight at most four represent exactly 725. The four missing characters are two distinct opposite pairs \(\{\pm\lambda,\pm\mu\}\) in the additive character group. The calculation identifies a character through its values on the six punctured generators. It checks both sets for each of the eleven punctures by enumerating physical labels and independently computing the minimum weight of a representing label by dynamic programming. The two missing pairs are nonzero and distinct, so \(\lambda,\mu\) are linearly independent over \(\mathbb F_3\).

Uniformity on five sites off \(i\) forces the Fourier coefficients of \(y\mapsto\|v_y\|^2\) at all nonidentity characters to vanish. Fourier inversion and normalization give \(\|v_y\|^2=1/729\). In particular, \(M(y)=729\,v_yv_y^\dagger\) is a rank-one projector for every \(y\).

For a traceless matrix \(A\) on site \(i\) and a physical diagonal phase label \(b\) of weight at most four off \(i\), the expectation of \(A\otimes Z_b\) vanishes by five-site uniformity. Thus all such characters have zero Fourier coefficient for \(y\mapsto\operatorname{Tr}(A M(y))\). At the trivial character, the one-site marginal fixes the mean of \(M\) to \(I_3/3\). At the other covered characters, the Fourier coefficient of \(M\) pairs to zero with all traceless matrices and also has trace zero, by the constant trace of \(M(y)\). It therefore vanishes. Fourier inversion now gives
\[
M(y)=\frac{I_3}{3}+X_{\lambda(y)}+Y_{\mu(y)},
\]
where \(\lambda,\mu\) are written as linear forms with values in \(\mathbb F_3\), and \(X_r,Y_s\) are Hermitian with \(\sum_r X_r=\sum_s Y_s=0\). Independence of the forms means that every pair of indices \((r,s)\) occurs equally often.

## Rank-one additive rigidity

Suppose both \(X\) and \(Y\) vary. Choose \(r,r'\) with \(X_r\ne X_{r'}\). For every \(s\), the difference of the corresponding projectors \(M_{r,s}-M_{r',s}=X_r-X_{r'}\) is the same nonzero traceless matrix. It has rank two, and its range is the span of the ranges of the two projectors. Hence all projectors in these two rows are supported on the same plane \(U\subset\mathbb C^3\).

Because \(Y\) varies, the projectors in row \(r\) span \(U\) as \(s\) varies. For any other row with \(X_{r''}\ne X_r\), applying the same difference argument to \(r,r''\) gives a plane containing the spans from row \(r\). This plane must also be \(U\). Rows with \(X_{r''}=X_r\) coincide with row \(r\). All nine projectors would therefore be supported on \(U\), contradicting their mean \(I_3/3\).

Thus \(M(y)\) depends on at most one of \(\lambda(y)\) and \(\mu(y)\). It cannot be constant, since its mean has rank three. Its three rank-one values sum to \(I_3\). Choosing a unit vector in each range gives an orthonormal basis, since the matrix with those vectors as columns has product with its adjoint equal to \(I_3\).

A unitary at site \(i\) sends that basis to the computational basis. It preserves every AME marginal, and the transformed state has exactly one nonzero amplitude above each \(y\in P\). Its support has size 729, contrary to the [arbitrary-phase 729-term exclusion](golay_phases.md) based on Golay uniqueness. This completes the proof.

The weight-two short representative is outside this argument. Splitting off both affected sites gives a joint local system, and a unitary on that pair need not preserve the five-site marginals that split it. Unrestricted AME(11,3) remains open.

Reproduce both character calculations from the repository root.

    python -B -S experiments/golay_flag_characters.py --verify experiments/golay-flag-characters.output.json
