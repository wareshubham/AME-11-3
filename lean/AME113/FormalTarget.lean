import AME113.Support
import AME113.GolayMain

/-!
# Formal targets

The five theorems that the companion pull request adds to
`FormalConjectures/OpenQuantumProblems/35.lean`, with the same names and statements, and complete
proofs. The definitions they use (`Config`, `StateVector`, `IsAME`, `ternaryGolayCode`, ...) are
those of `AME113/Defs.lean`, copied from `35.lean`.
-/

namespace OpenQuantumProblem35

/-- Every computational-basis amplitude of an $\mathrm{AME}(11,3)$ state has squared modulus at most
$3^{-6}$. -/
theorem ame_11_3_normSq_le {ψ : StateVector 11 3} (hψ : IsAME ψ) (x : Config 11 3) :
    ‖ψ x‖ ^ 2 ≤ 1 / 729 :=
  AME113.normSq_le hψ x

/-- If an amplitude of an $\mathrm{AME}(11,3)$ state attains $|\psi(x)|^2 = 3^{-6}$, then $\psi$
vanishes at Hamming distance $1$, $2$, $3$, $4$, $7$ and $10$ from $x$. -/
theorem ame_11_3_eq_zero_of_normSq_eq {ψ : StateVector 11 3} (hψ : IsAME ψ) {x y : Config 11 3}
    (hx : ‖ψ x‖ ^ 2 = 1 / 729) (hxy : hammingDist x y ∈ ({1, 2, 3, 4, 7, 10} : Finset ℕ)) :
    ψ y = 0 :=
  AME113.eq_zero_of_normSq_eq hψ hx hxy

/-- The number of nonzero computational-basis amplitudes of an $\mathrm{AME}(11,3)$ state is $729$ or
at least $735$. -/
theorem ame_11_3_ncard_support_eq_or_ge {ψ : StateVector 11 3} (hψ : IsAME ψ) :
    {x : Config 11 3 | ψ x ≠ 0}.ncard = 729 ∨ 735 ≤ {x : Config 11 3 | ψ x ≠ 0}.ncard :=
  AME113.ncard_support_eq_or_ge hψ

/-- If an $\mathrm{AME}(11,3)$ state has exactly $729$ nonzero amplitudes, its support is a ternary
code of minimum distance at least $5$. -/
theorem ame_11_3_five_le_hammingDist {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (h : {x : Config 11 3 | ψ x ≠ 0}.ncard = 729) {x y : Config 11 3} (hx : ψ x ≠ 0)
    (hy : ψ y ≠ 0) (hxy : x ≠ y) : 5 ≤ hammingDist x y :=
  AME113.five_le_hammingDist_of_ncard_eq hψ h hx hy hxy

/-- No $\mathrm{AME}(11,3)$ state is supported on the ternary Golay code. -/
theorem ame_11_3_not_supported_on_ternaryGolayCode {ψ : StateVector 11 3} (hψ : IsAME ψ) :
    ¬ ∀ x, ψ x ≠ 0 → x ∈ ternaryGolayCode :=
  AME113.not_supported_on_golay hψ

end OpenQuantumProblem35
