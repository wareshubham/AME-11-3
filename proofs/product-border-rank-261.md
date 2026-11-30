# A hypothetical AME(11,3) has complex border rank at least 261

Suppose a normalized eleven-qutrit AME state \(\psi\) is a norm limit of sums of at most \(r\) eleven-site complex product terms. Five-versus-six flattening rank already gives \(r\ge243\). We show that \(r\le260\) is impossible.

## Nested limits of product-factor spans

Fix a seven-site set \(T\). For \(S=T\) or \(S=T\setminus\{i\}\), take the span \(W_{S,n}\) of the products on \(S\) obtained by restricting all \(r\) product terms of the \(n\)-th approximant. We may make arbitrarily small perturbations of the decompositions so these spans have dimension \(r\) simultaneously. For each fixed \(S\), the full-rank condition is nonempty and algebraically open, since \(r\le260<3^{|S|}\) and distinct computational product vectors furnish independent columns on \(S\). The finite intersection of the conditions is dense. Pad shorter decompositions and choose perturbation sizes separately for each approximant so the tensor limit remains \(\psi\), even if the original factors or coefficients diverge.

Pass to a simultaneous convergent subsequence of the finitely many spans in the Grassmannians and call the limiting spaces \(W_S\). They contain the marginal supports: the projector onto each \(W_{S,n}\) fixes the image of the \(n\)-th \(S\)-flattening, and this identity passes to the limit. The inclusions \(W_{T,n}\subseteq W_{T\setminus\{i\},n}\otimes\mathbb C^3_i\) also pass to the limit.

## Projector overlap inequalities

Let \(Q\) be the rank-81 support projector of \(\rho_T\), and let \(P_i\) be the rank-729 projector obtained by lifting the rank-243 support of \(\rho_{T\setminus\{i\}}\) by the identity on site \(i\). These ranks follow from the fully mixed complementary marginals. Positivity and consistency under partial trace give \(Q\le P_i\). For \(i\ne j\), the five common sites \(T\setminus\{i,j\}\) receive the identity after tracing the remaining site of each six-site support projector. Hence

\[
\operatorname{Tr}(P_iP_j)=243.
\]

Explicitly, the trace of the product of the two lifted operators equals the trace of the product of their partial traces onto those five common sites. Each six-site support projector is \(243\) times its marginal, so both partial traces are the identity.

Use \(Q^\perp\) as the ambient space of dimension \(D=2106\). Put \(R_i=P_i-Q\), so each \(R_i\) has rank 648 and \(\operatorname{Tr}(R_iR_j)=162\) for \(i\ne j\). Let \(X\) be the projector onto \(W_T\cap Q^\perp\), of rank \(x=r-81\). By the nesting above, \(X\) lies in the lifted \(r\)-dimensional six-site product span, whose projector dominates \(P_i\) and differs from \(P_i\) by a rank-\(3(r-243)\) projector. Consequently

\[
\operatorname{Tr}(XR_i)\ge x-3(r-243).
\]

The operator \(B=\sum_i R_i-(28/13)I_{Q^\perp}\) has trace zero and \(\operatorname{Tr}(B^2)=20412/13\). The trace identity follows from \(7\cdot648=(28/13)D\). The squared trace follows from \(7\cdot648+42\cdot162-(28/13)^2D=20412/13\). Summing the lower bounds and then using the Hilbert–Schmidt Cauchy–Schwarz inequality with \(X-(x/D)I_{Q^\perp}\) gives

\[
7\left(\frac{9x}{13}-3(r-243)\right)
\le \operatorname{Tr}(XB)
\le \sqrt{x(1-x/D)\,\frac{20412}{13}}.
\]

At \(r=260\), the lower bound is positive and the difference of squared bounds is

\[
\frac{6636^2-126\cdot179\cdot1927}{169}
=\frac{574938}{169}>0.
\]

For \(243\le r\le260\), the positive lower bound is decreasing in \(r\), and the upper bound is increasing because \(x<D/2\). The contradiction holds throughout the interval. Thus any AME(11,3) has complex border rank at least 261. This bound concerns arbitrary product terms and their limits. The earlier [bound of 244](product-border-rank.md) uses a different argument based on the structure of six-site product rays.
