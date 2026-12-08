# Exact degree inequalities for six-site cross-sign completion

In the [six-site completion problem](https://github.com/wareshubham/AME-11-3/blob/a44e2b9744ee46a586d9f2107985c520ec8a333a/handovers/four-copy-cross-sign/HANDOVER.md), let \(D_i\) be the residual matrix on the sixteen even-parity outside words for a retained sign word of weight \(i\in\{0,2,4,6\}\). Then
\[
 D_0\preceq D_6+15D_2+15D_4,\qquad
 D_6\preceq D_0+15D_2+15D_4 .
 \tag{1}
\]
These are necessary constraints on the four-copy diagonal law and can be tested without introducing completion variables.

For a physical completion, denote by \(X_{\alpha\beta}\succeq0\) the real Gram for a distinct pair of retained words in the [cross-sign analysis](four-copy-cross-sign-coherence.md). In real coordinates \(X_{\alpha\beta}=X_{\beta\alpha}\). The residual \(D_\alpha\) is the sum of the edge Grams incident to \(\alpha\). Fix the singleton word of weight zero. Summing the residuals of every other retained word includes each edge incident to that singleton once and all other edges twice. The difference from \(D_0\) is positive. There are 15 retained words of weight two, 15 of weight four and one of weight six. After site averaging this gives the first inequality of (1). Interchanging zero and six gives the other. They use completion compatibility across different retained words; positivity of individual residuals alone does not imply them.

## Exact coefficients for a seed audit

For outside masks \(B,C\) let \(b=|B|,c=|C|,t=|B\cap C|\). A retained word of weight \(i\) forces full sign shape
\[
 (m_{++},m_{+-},m_{-+},m_{--})
   =(11-i-b-c+t,c-t,b-t,i+t).
\]
The unnormalized overlap subtracted from the diagonal target in \(D_i\) is the four-copy expectation of pair exchange on the six retained sites, conditioned on the full two-pair sign word. For count word \(n\) of this shape, its coefficient is
\[
 \frac{K_i(n_5,n_8)\,K_{6-i}(n_0+n_4,n_1)}
 {\binom{11}{m_{++},m_{+-},m_{-+},m_{--}}
        \binom{m_{--}}{i}\binom{m_{++}}{6-i}},
 \qquad
 K_a(x,y)=\sum_j(-1)^j\binom yj\binom x{a-j}.
\]
This uses **raw certificate indices**. Among equal-plus signs, pair exchange is positive on the trivial and pairing lines and negative on the standard line. Among equal-minus signs it is positive on the pairing line and negative on the sign-twisted standard line. The multinomial divides out the number of full sign words of the given shape, and the last two factors average the exchange over the compatible retained choices. The exact diagonal target is \(\mathbf1_{B=C}p_{i+b}/3^{10}\).

## Registered exact test

Evaluate the two matrices in (1) on the archived [full four-copy Gram point](../certificates/four_copy_full_gram_sdp.json.gz) at aa50fb86. Use the original count source from that revision and identify the exchange signs from the character trace at \((13)(24)\). Use one process, exact integer or rational symmetric elimination, no seed, a 120-second wall bound and a 1 GiB address-space cap. Retain any zero pivot, negative direction or exact pass. This is a fixed-seed audit and does not duplicate the full feasibility run.

## Exact degree result and a constructive follow-up

Both degree matrices are positive definite at the archived point, each with 16 positive pivots after exact fraction-free elimination. The input certificate blob was a84db1822b548af4e49cb5417734cb6fd70ba7fe and the count-order source blob was 5ae07dc0147bc985326cafbdd6e923a8c3693817.

A sufficient condition for the even completion can be checked with one further matrix. If all four \(D_i\) are positive and \(15D_2-D_0-D_6\succeq0\), assign \(X_{02}=D_0/15\), \(X_{26}=D_6/15\), \(X_{22}=(D_2-(D_0+D_6)/15)/14\), and \(X_{44}=D_4/14\). Set all other even edges to zero. The degree rule then holds at every layer, since weights two and four each have 15 words and each singleton has one. The odd completion always exists if its residuals are positive: each odd layer has more than one word and can use only its own same-layer edges, dividing its residual by the layer size minus one. These are exact sufficient conditions for the completion with no shared four-copy representation claim.

Register the additional sufficient-condition check on the same pinned inputs with the same budget. Check all seven residual matrices and the weight-two surplus by exact elimination, then verify the constructed edge row equations if it passes. Failure of the surplus test alone does not exclude another completion.

All seven residual matrices and the weight-two surplus had 16 strictly positive pivots. The resulting rational completion used only the four even edge types and the three odd same-layer edge types above. Exact substitution passed every layer equation. Thus the archived diagonal law has a feasible six-site completion in this sense. The completion does not supply a common resolved four-copy state, and the archived law still fails the [variance equality](paired-swap-variance-row.md#exact-replay-result).
