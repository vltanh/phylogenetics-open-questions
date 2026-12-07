module

public import BalancedConcordance.Defs

set_option autoImplicit false

public section

namespace BalancedConcordance

open scoped BigOperators

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {g : ℕ}

omit [Nonempty T] in
theorem preserve_stratum (a γ : ℝ) (ha : 0 < a) (hγ : 0 < γ)
    (keepLargest : Bool) (h : ℕ × ℕ) :
    massOn (prior (T := T) (g := g) a γ keepLargest) (fun z => key keepLargest z = h) =
      massOn (prior (T := T) (g := g) a 1 keepLargest) (fun z => key keepLargest z = h) := by
  sorry

theorem dirichlet_ratio_transfer (a β : ℝ) (ha : 0 < a) (hβ : a < β) (u v : ℕ)
    (gap : u + 1 < v) :
    (rising β u / rising a u) * (rising β v / rising a v) <
      (rising β (u+1) / rising a (u+1)) * (rising β (v-1) / rising a (v-1)) := by
  sorry

theorem stratum_event_order (a γ δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) (hdγ : δ ≤ γ)
    (keepLargest : Bool) (h : ℕ × ℕ) (L : (Fin g → T) → ℝ)
    (hL : ∀ z, 0 ≤ L z) (pos : ∃ z, key keepLargest z = h ∧ 0 < L z)
    (event : (Fin g → T) → Prop)
    (hSep : ∀ x y, key keepLargest x = h → event x →
      key keepLargest y = h → ¬ event y → agreeingPairs y ≤ agreeingPairs x) :
    within (fun z => prior a δ keepLargest z * L z) event (fun z => key keepLargest z = h) ≤
    within (fun z => prior a γ keepLargest z * L z) event (fun z => key keepLargest z = h) := by
  sorry

theorem degree_stochastic_order (a γ δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) (hdγ : δ ≤ γ)
    (keepLargest : Bool) (h : ℕ × ℕ) (L : (Fin g → T) → ℝ)
    (hL : ∀ z, 0 ≤ L z) (pos : ∃ z, key keepLargest z = h ∧ 0 < L z) (d : ℕ) :
    within (fun z => prior a δ keepLargest z * L z) (fun z => d ≤ agreeingPairs z)
        (fun z => key keepLargest z = h) ≤
      within (fun z => prior a γ keepLargest z * L z) (fun z => d ≤ agreeingPairs z)
        (fun z => key keepLargest z = h) := by
  sorry

theorem exact_conditional (a γ : ℝ) (ha : 0 < a) (hγ : 0 < γ) (keepLargest : Bool)
    (z : Fin g → T) (i : Fin g) (L : T → ℝ)
    (_hL : ∀ t, 0 ≤ L t) (_pos : ∃ t, 0 < L t) (t : T) :
    norm (fun s => L s * prior a γ keepLargest (Function.update z i s)) t =
      norm (localWeight a γ keepLargest z i L) t := by
  sorry

omit [Nonempty T] in
theorem two_gap_geometry (z : Fin g → T) (hk : clusters z = 2) :
    4 * (agreeingPairs z : ℝ) = (g : ℝ)^2 + (twoGap z : ℝ)^2 - 2*g := by
  sorry

theorem two_gap_order (a γ δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) (hdγ : δ ≤ γ) (d : ℕ) :
    within (prior (T := T) (g := g) a δ false) (fun z => d ≤ twoGap z)
      (fun z => clusters z = 2) ≤
      within (prior (T := T) (g := g) a γ false) (fun z => d ≤ twoGap z)
        (fun z => clusters z = 2) := by
  sorry

omit [Nonempty T] in
theorem minor_gap_geometry (z : Fin g → T) (hk : clusters z = 3) :
    4 * ((agreeingPairs z : ℝ) - ((largest z).choose 2 : ℝ)) =
      ((g : ℝ) - largest z)^2 + (minorGap z : ℝ)^2 -
        2 * ((g : ℝ) - largest z) := by
  sorry

theorem minor_gap_order (a γ δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) (hdγ : δ ≤ γ) (d : ℕ) :
    within (prior (T := T) (g := g) a δ true) (fun z => d ≤ minorGap z)
      (fun z => clusters z = 3) ≤
      within (prior (T := T) (g := g) a γ true) (fun z => d ≤ minorGap z)
        (fun z => clusters z = 3) := by
  sorry

end BalancedConcordance
