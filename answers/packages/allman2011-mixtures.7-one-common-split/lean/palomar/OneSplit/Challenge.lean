import OneSplit.Defs

set_option autoImplicit false

namespace OneSplitChallenge

open OneSplit

/-- Theorem 1. Generic GM recovery, including competitors lacking a shared split. -/
theorem gm_one_shared_split {n q r : ℕ} (hn : 4 ≤ n) (hq : 4 ≤ q)
    (hr : 2 ≤ r) (hbound : r * q ≤ (q - 1) ^ 2)
    (Ts : Fin r → Tree n) (hTrees : ∀ s, Binary (Ts s)) (hs : SharesSplit Ts) :
    ∃ bad : MvPolynomial (GMIndex n q r) ℝ, bad ≠ 0 ∧
      ∀ (x : GMChart n q r), GMPositive x → MvPolynomial.eval x bad ≠ 0 →
        ∀ (Us : Fin r → Tree n) (y : GMChart n q r),
          (∀ s, Binary (Us s)) → GMStochastic y → gmLaw Ts x = gmLaw Us y →
          GMEquivalent Ts Us x y := by
  sorry

/-- Theorem 2. Almost-everywhere recovery in normalized stationary GTR coordinates. -/
theorem gtr_one_shared_split {n : ℕ} (hn : 4 ≤ n)
    (Ts : Fin 2 → Tree n) (hTrees : ∀ s, Binary (Ts s)) (hs : SharesSplit Ts) :
    ∃ bad : Set (GTRChart n), MeasureTheory.volume bad = 0 ∧
      ∀ (x : GTRChart n), GTRPositive x → x ∉ bad →
        ∀ (Us : Fin 2 → Tree n) (y : GTRChart n),
          (∀ s, Binary (Us s)) → GTRPositive y → gtrLaw Ts x = gtrLaw Us y →
          GTREquivalent Ts Us x y := by
  sorry

end OneSplitChallenge
