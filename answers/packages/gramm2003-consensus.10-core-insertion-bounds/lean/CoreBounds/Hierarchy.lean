module
public import CoreBounds.Bounds

/-! # Core hierarchy and the finite update neighborhood -/
@[expose] public section
namespace CoreBounds
open scoped BigOperators

 theorem selected_mono {α : Type*} [DecidableEq α]
    (C D Q : Finset α) (hCD : C ⊆ D) (hQ : selected C Q) : selected D Q := by
  have hsub : Q \ D ⊆ Q \ C := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxQ, hxD⟩
    exact Finset.mem_sdiff.mpr ⟨hxQ, fun hxC => hxD (hCD hxC)⟩
  exact le_trans (Finset.card_le_card hsub) hQ

 theorem core_hierarchy {α τ : Type*} [DecidableEq α]
    [Fintype τ] [Nonempty τ] (supports : Finset (Finset α))
    (cost : τ → Finset α → ℚ) (C D : Finset α)
    (hCD : C ⊆ D) (hnonneg : ∀ t Q, 0 ≤ cost t Q) :
    selectedOptimum supports cost C ≤ selectedOptimum supports cost D := by
  classical
  apply minimum_mono
  intro t
  apply Finset.sum_le_sum
  intro Q hQ
  by_cases hC : selected C Q
  · have hD := selected_mono C D Q hCD hC
    simp only [hC, hD, if_true]
    exact le_rfl
  · by_cases hD : selected D Q
    · simp only [hC, hD, if_false, if_true]
      exact hnonneg t Q
    · simp [hC, hD]

 theorem full_core_exact {α τ : Type*} [DecidableEq α]
    [Fintype τ] [Nonempty τ] (supports : Finset (Finset α))
    (cost : τ → Finset α → ℚ) (U : Finset α)
    (hsub : ∀ Q ∈ supports, Q ⊆ U) :
    selectedOptimum supports cost U = minimum (fun t => ∑ Q ∈ supports, cost t Q) := by
  classical
  unfold selectedOptimum
  apply congrArg minimum
  funext t
  apply Finset.sum_congr rfl
  intro Q hQ
  have h : selected U Q := by
    unfold selected
    rw [Finset.sdiff_eq_empty_iff_subset.mpr (hsub Q hQ)]
    simp
  simp [h]

 theorem replacement_injective {α : Type*} [DecidableEq α]
    (K : Finset α) (a b x y : α)
    (ha : a ∈ K) (hb : b ∈ K) (hx : x ∉ K) (hy : y ∉ K)
    (heq : replacement K a x = replacement K b y) : a = b ∧ x = y := by
  have hx' : x ∈ replacement K b y := by
    rw [← heq]
    simp [replacement]
  have hxy : x = y := by
    rcases Finset.mem_insert.mp hx' with h | h
    · exact h
    · exact False.elim (hx (Finset.mem_of_mem_erase h))
  subst y
  have hab : a = b := by
    by_contra h
    have ha' : a ∈ replacement K b x := by
      apply Finset.mem_insert_of_mem
      exact Finset.mem_erase.mpr ⟨h, ha⟩
    have ha'' : a ∈ replacement K a x := by simpa only [heq] using ha'
    rcases Finset.mem_insert.mp ha'' with hax | ha''
    · exact hx (hax ▸ ha)
    · exact Finset.notMem_erase a K ha''
  exact ⟨hab, rfl⟩

 theorem replacement_not_center {α : Type*} [DecidableEq α]
    (K : Finset α) (a x : α) (ha : a ∈ K) (hx : x ∉ K) :
    replacement K a x ≠ K := by
  intro h
  have : x ∈ replacement K a x := by simp [replacement]
  exact hx (h ▸ this)

/-- The indexed update neighborhood has one unchanged center index plus one
index for each removed core label and outside label. Replacement injectivity
above proves these are distinct concrete four-cores. -/
 theorem update_neighborhood_count (outside : ℕ) :
    Fintype.card (Option (Fin 4 × Fin outside)) = 4 * outside + 1 := by
  simp [Fintype.card_option, Fintype.card_prod]

 theorem selected_sum_update_locality {α τ : Type*} [DecidableEq α]
    (supports : Finset (Finset α)) (C K : Finset α)
    (cost newCost : τ → Finset α → ℚ) (t : τ)
    (houtside : ¬ selected C K)
    (hunchanged : ∀ Q, Q ≠ K → cost t Q = newCost t Q) :
    (∑ Q ∈ supports, if selected C Q then cost t Q else 0) =
      ∑ Q ∈ supports, if selected C Q then newCost t Q else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro Q _
  by_cases hQ : Q = K
  · subst Q
    simp [houtside]
  · rw [hunchanged Q hQ]

end CoreBounds
