import CoupledQuartets.Defs

open CoupledQuartets
open scoped BigOperators

namespace CoupledQuartetsChallenge

theorem advance_decreases {v : ℕ} (N : Network v) (s : QuartetState v)
    (a : Label → Slot) (h : (latest s).val ≠ 0) :
    (∑ i : Label, (advance N s a i).val) < ∑ i : Label, (s i).val := by
  sorry

theorem cf_distribution {v : ℕ} (N : Network v) (h : valid N)
    (common : Bool) (s : QuartetState v) :
    (∀ i, 0 ≤ cf N common s i) ∧ (∑ i, cf N common s i) = 1 := by
  sorry

theorem shared_state_count (v : ℕ) : Fintype.card (QuartetState v) = v^4 := by
  sorry

theorem cf_polynomial {v : ℕ} (shape : Network v) (common : Bool)
    (s : QuartetState v) (i : Resolution) :
    ∃ P : MvPolynomial (Parameter v) ℚ,
      ∀ N : Network v, N.parent = shape.parent →
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) (parameters N) P = cf N common s i := by
  sorry

theorem zero_survival_displayed_law {v : ℕ} (N : Network v)
    (h : valid N) (zero : ∀ x j, N.survival x j = 0)
    (binary : ∀ x, (possibleChildren N x).card ≤ 2)
    (s : QuartetState v) (distinct : Function.Injective s)
    (leaf : ∀ i, possibleChildren N (s i) = ∅) (i : Resolution) :
    cf N true s i = switchLaw N s i := by
  sorry

theorem profile_attained {q : ℕ} (I : Set (CFTable q)) (h : IsCompact I)
    (hne : I.Nonempty) (c : Counts q) :
    ∃ p ∈ I, score c p = profile I c ∧ ∀ b ∈ I, score c b ≤ score c p := by
  sorry

theorem profile_equivalence {q : ℕ} (I J : Set (CFTable q))
    (hi : IsCompact I) (hj : IsCompact J) (hni : I.Nonempty) (hnj : J.Nonempty)
    (hci : ∀ p ∈ I, isCF p) (hcj : ∀ p ∈ J, isCF p) :
    I = J ↔ ∀ c : Counts q, equalTotal c → profile I c = profile J c := by
  sorry

end CoupledQuartetsChallenge
