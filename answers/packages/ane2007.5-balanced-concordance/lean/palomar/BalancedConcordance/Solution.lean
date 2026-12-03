import BalancedConcordance.Defs

open scoped BigOperators
open BalancedConcordance

namespace BalancedConcordanceChallenge

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {g : ℕ}

theorem preserve_stratum (a γ : ℝ) (ha : 0 < a) (hγ : 0 < γ)
    (keepLargest : Bool) (h : ℕ × ℕ) :
    massOn (prior (T := T) (g := g) a γ keepLargest) (fun z => key keepLargest z = h) =
      massOn (prior (T := T) (g := g) a 1 keepLargest) (fun z => key keepLargest z = h) := by
  sorry

theorem degree_stochastic_order (a γ δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) (hdγ : δ ≤ γ)
    (keepLargest : Bool) (h : ℕ × ℕ) (L : (Fin g → T) → ℝ)
    (hL : ∀ z, 0 ≤ L z) (pos : ∃ z, key keepLargest z = h ∧ 0 < L z) (d : ℕ) :
    within (fun z => prior a δ keepLargest z * L z) (fun z => d ≤ agreeingPairs z)
        (fun z => key keepLargest z = h) ≤
      within (fun z => prior a γ keepLargest z * L z) (fun z => d ≤ agreeingPairs z)
        (fun z => key keepLargest z = h) := by
  sorry

theorem two_gap_order (a γ δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) (hdγ : δ ≤ γ) (d : ℕ) :
    within (prior (T := T) (g := g) a δ false) (fun z => d ≤ twoGap z)
      (fun z => clusters z = 2) ≤
      within (prior (T := T) (g := g) a γ false) (fun z => d ≤ twoGap z)
        (fun z => clusters z = 2) := by
  sorry

theorem minor_gap_order (a γ δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) (hdγ : δ ≤ γ) (d : ℕ) :
    within (prior (T := T) (g := g) a δ true) (fun z => d ≤ minorGap z)
      (fun z => clusters z = 3) ≤
      within (prior (T := T) (g := g) a γ true) (fun z => d ≤ minorGap z)
        (fun z => clusters z = 3) := by
  sorry

theorem coefficient_normalizer (a γ : ℝ) (ha : 0 < a) (hγ : 0 < γ) (k m : ℕ) :
    massOn (rawWeight (T := T) (g := g) a γ)
        (fun z => clusters z = k ∧ largest z ≤ m) =
      ((Fintype.card T).choose k : ℝ) * g.factorial * coeff a γ m k g := by
  sorry

theorem exact_conditional (a γ : ℝ) (ha : 0 < a) (hγ : 0 < γ) (keepLargest : Bool)
    (z : Fin g → T) (i : Fin g) (L : T → ℝ)
    (hL : ∀ t, 0 ≤ L t) (pos : ∃ t, 0 < L t) (t : T) :
    norm (fun s => L s * prior a γ keepLargest (Function.update z i s)) t =
      norm (localWeight a γ keepLargest z i L) t := by
  sorry

theorem strict_pair_change (a γ : ℝ) (ha : 0 < a) (hγ : 0 < γ) (hlt : γ < 1)
    (keepLargest : Bool) (hg : 2 ≤ g)
    (pos : ∃ z y : Fin g → T, key keepLargest z = key keepLargest y ∧
      agreeingPairs z < agreeingPairs y) :
    agreementProbability (prior (T := T) (g := g) a γ keepLargest) hg <
      agreementProbability (prior (T := T) (g := g) a 1 keepLargest) hg := by
  sorry

theorem dirichlet_ratio_transfer (a β : ℝ) (ha : 0 < a) (hβ : a < β) (u v : ℕ)
    (gap : u + 1 < v) :
    (rising β u / rising a u) * (rising β v / rising a v) <
      (rising β (u+1) / rising a (u+1)) * (rising β (v-1) / rising a (v-1)) := by
  sorry

end BalancedConcordanceChallenge
