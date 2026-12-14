import CherryMRP.Defs

namespace CherryMRP
noncomputable section
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

@[simp] theorem mem_pairs {X e : Finset α} :
    e ∈ pairs X ↔ e ⊆ X ∧ e.card = 2 := by
  simp [pairs]

@[simp] theorem leafStates_empty (X : Finset α) : leafStates X ∅ = ∅ := by
  simp [leafStates]

theorem leafStates_singleton {X C : Finset α} (hC : C ⊆ X) :
    leafStates X {C} = C := by
  ext x
  by_cases hx : x ∈ C
  · simp [leafStates, Finset.filter_insert, Finset.filter_singleton, hx, hC hx]
  · simp [leafStates, Finset.filter_insert, Finset.filter_singleton, hx]

theorem leafStates_pair {X : Finset α} {a b : α}
    (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) :
    leafStates X {{a}, {b}} = ({a, b} : Finset α) := by
  have hs : ({a} : Finset α) ≠ {b} := by simpa using hab
  ext x
  by_cases hxa : x = a
  · subst x; simp [leafStates, Finset.filter_insert, Finset.filter_singleton, ha, hab, hab.symm, hs]
  · by_cases hxb : x = b
    · subst x; simp [leafStates, Finset.filter_insert, Finset.filter_singleton, hb, hab, hab.symm, hs]
    · simp [leafStates, Finset.filter_insert, Finset.filter_singleton, hxa, hxb, hs]

theorem fitch_spec {X A : Finset α} {H : Family α}
    (h : ∃ k, Feasible X H A k) : Feasible X H A (fitchScore X H A) := by
  classical
  simp only [fitchScore, dif_pos h]
  exact Nat.find_spec h

theorem fitch_le {X A : Finset α} {H : Family α} {k : ℕ}
    (h : Feasible X H A k) : fitchScore X H A ≤ k := by
  have hex : ∃ j, Feasible X H A j := ⟨k, h⟩
  classical
  simp only [fitchScore, dif_pos hex]
  exact Nat.find_min' hex h

theorem fitch_pos {X A : Finset α} {H : Family α}
    (hA : A.Nonempty) (hex : ∃ k, Feasible X H A k) : 0 < fitchScore X H A := by
  rcases fitch_spec hex with ⟨D, hDH, hcard, hstates⟩
  by_contra h
  have hz : D.card = 0 := by omega
  have hD : D = ∅ := Finset.card_eq_zero.mp hz
  subst D
  have : A = ∅ := by simpa using hstates.symm
  exact hA.ne_empty this

theorem one_change_iff {X A : Finset α} {H : Family α}
    (hH : IsHierarchy X H) (hA : A.Nonempty) (hAX : A ⊆ X)
    (hex : ∃ k, Feasible X H A k) :
    fitchScore X H A = 1 ↔ A ∈ H := by
  constructor
  · intro h
    rcases fitch_spec hex with ⟨D, hDH, hcard, hstates⟩
    rw [h] at hcard
    rcases Finset.card_eq_one.mp hcard with ⟨C, rfl⟩
    have hCH : C ∈ H := hDH (by simp)
    have hCX : C ⊆ X := (hH.2.2.1 C hCH).2
    rw [leafStates_singleton hCX] at hstates
    simpa [← hstates] using hCH
  · intro hAH
    have hf : Feasible X H A 1 := by
      refine ⟨{A}, ?_, by simp, leafStates_singleton hAX⟩
      simpa using hAH
    have hle := fitch_le hf
    have hpos := fitch_pos hA hex
    omega

set_option maxHeartbeats 800000 in
/-- Literal pair-character parsimony, including arbitrary multifurcations. -/
theorem pair_character_cost {X e : Finset α} {H : Family α}
    (hH : IsHierarchy X H) (he : e ∈ pairs X) :
    fitchScore X H e = if e ∈ H then 1 else 2 := by
  rcases mem_pairs.mp he with ⟨heX, hecard⟩
  rcases Finset.card_eq_two.mp hecard with ⟨a, b, hab, rfl⟩
  have ha : a ∈ X := heX (by simp)
  have hb : b ∈ X := heX (by simp)
  have hs : ({a} : Finset α) ≠ {b} := by simpa using hab
  have hf : Feasible X H ({a, b} : Finset α) 2 := by
    have heq := leafStates_pair (X := X) (a := a) (b := b) ha hb hab
    have hcard : ({{a}, {b}} : Family α).card = 2 := by simp [hs]
    refine ⟨_, ?_, hcard, ?_⟩
    swap
    · exact heq
    intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact hH.2.1 a ha
    · exact hH.2.1 b hb
  have hex : ∃ k, Feasible X H ({a, b} : Finset α) k := ⟨2, hf⟩
  have hpos := fitch_pos (Finset.insert_nonempty a {b}) hex
  have hle := fitch_le hf
  have hone := one_change_iff hH (Finset.insert_nonempty a {b}) heX hex
  split_ifs with hmem
  · exact hone.mpr hmem
  · have hne : fitchScore X H ({a, b} : Finset α) ≠ 1 := by
      intro h; exact hmem (hone.mp h)
    omega

/-- The mathematical objective is derived from state-change parsimony. -/
theorem mrp_score_identity {X : Finset α} {H : Family α}
    (w : Finset α → ℚ) (hH : IsHierarchy X H) :
    mrpScore X w H = 2 * totalWeight X w - weight w (cherries X H) := by
  classical
  unfold mrpScore totalWeight weight cherries
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e he
  rw [pair_character_cost hH he]
  by_cases h : e ∈ H <;> simp [h] <;> ring

end
end CherryMRP
