module

public import EditNormalization.BinaryNormalization
public import EditNormalization.Distances

@[expose] public section

namespace EditNormalization
variable {α : Type*} {w : Costs} {τ : α → α → ℝ}

/-- Two same-direction swaps move one distinct letter across two equal letters. -/
theorem binary_separating_script (a b : α) (hab : a ≠ b) :
    Script w τ [a,a,b] [b,a,a] (2 * τ a b) := by
  have h : Script w τ [a,a,b] [b,a,a] (τ a b + τ a b) :=
    Script.cons (Step.swap [a] [] a b hab)
      (Script.step (Step.swap [] [a] a b hab))
  simpa only [two_mul] using h

/-- Exact finite obstruction. A restricted alignment with a gap pays an
insertion and a deletion; one with no gap must substitute both unequal ends. -/
theorem binary_witness_lower (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b)
    (a b : α) (hab : a ≠ b) {k : ℝ}
    (h : Restricted w τ [a,a,b] [b,a,a] k) : swapThreshold w ≤ k := by
  have hS : swapThreshold w ≤ 2 * w.substitution := min_le_left _ _
  have hID : swapThreshold w ≤ w.insertion + w.deletion := min_le_right _ _
  have hI := hw.1
  have hD := hw.2.1
  have hSub := hw.2.2
  have hT := ht a b hab
  casesm* Restricted _ _ _ _ _
  all_goals simp_all only [ne_eq, not_true_eq_false]
  all_goals linarith

/-- Either two substitutions or one insertion and deletion attains the
three-letter binary obstruction, independently of the swap costs. -/
theorem binary_witness_attains (a b : α) :
    Basic w [a,a,b] [b,a,a] (swapThreshold w) := by
  by_cases hs : 2 * w.substitution ≤ w.insertion + w.deletion
  · have h : Basic w [a,a,b] [b,a,a]
        (w.substitution + (w.substitution + 0)) :=
        .sub a b (.keep a (.sub b a .nil))
    have hc : w.substitution + (w.substitution + 0) = 2 * w.substitution := by ring
    simpa only [hc, swapThreshold, min_eq_left hs] using h
  · have h : Basic w [a,a,b] [b,a,a]
        (w.insertion + (w.deletion + 0)) :=
        .ins b (.keep a (.keep a (.del b .nil)))
    have hc : w.insertion + (w.deletion + 0) = w.insertion + w.deletion := by ring
    simpa only [hc, swapThreshold, min_eq_right (le_of_not_ge hs)] using h

theorem binary_witness_restrictedDistance (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b) (a b : α) (hab : a ≠ b) :
    restrictedDistance w τ [a,a,b] [b,a,a] = swapThreshold w := by
  apply le_antisymm
  · exact csInf_le (restricted_costs_bddBelow hw ht _ _)
      (binary_witness_attains a b).restricted
  · apply le_csInf (restricted_costs_nonempty _ _)
    intro k hk
    exact binary_witness_lower hw ht a b hab hk

/-- The exact binary criterion permits swaps that are cheaper than any
ordinary-edit simulation, unlike the criterion on an alphabet with a third letter. -/
theorem binary_normalizes_iff (hα : BinaryAlphabet α) (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b) :
    Normalizes w τ ↔ ∀ a b : α, a ≠ b → swapThreshold w ≤ 2 * τ a b := by
  refine ⟨?_, binary_normalizes_of_threshold hα hw ht⟩
  intro hn a b hab
  obtain ⟨d, hd, hb⟩ := hn _ _ _ (binary_separating_script a b hab)
  exact (binary_witness_lower hw ht a b hab hd).trans hb

/-- Complete all-string classification for an alphabet of at most two letters,
with independent directed swap costs and arbitrary nonnegative ordinary costs. -/
theorem binary_distances_eq_iff (hα : BinaryAlphabet α) (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b) :
    (∀ x y : List α, restrictedDistance w τ x y = unrestrictedDistance w τ x y) ↔
      ∀ a b : α, a ≠ b → swapThreshold w ≤ 2 * τ a b := by
  refine ⟨?_, ?_⟩
  · intro heq a b hab
    have hbound := unrestrictedDistance_le hw ht (binary_separating_script a b hab)
    rw [← heq, binary_witness_restrictedDistance hw ht a b hab] at hbound
    exact hbound
  · intro h x y
    exact distances_eq_of_normalizes hw ht (binary_normalizes_of_threshold hα hw ht h) x y

/-- The four uniform scalar costs specialize to the familiar half-threshold. -/
theorem binary_uniform_distances_eq_iff [Nontrivial α] (hα : BinaryAlphabet α)
    (hw : w.Nonnegative) (T : ℝ) (hT : 0 ≤ T) :
    (∀ x y : List α, restrictedDistance w (fun _ _ => T) x y =
      unrestrictedDistance w (fun _ _ => T) x y) ↔
        min w.substitution ((w.insertion + w.deletion) / 2) ≤ T := by
  rw [binary_distances_eq_iff hα hw (fun _ _ _ => hT)]
  have hh : (∀ a b : α, a ≠ b → swapThreshold w ≤ 2 * T) ↔
      swapThreshold w ≤ 2 * T := by
    refine ⟨?_, fun h _ _ _ => h⟩
    intro h
    obtain ⟨a,b,hab⟩ := exists_pair_ne α
    exact h a b hab
  rw [hh]
  change min (2 * w.substitution) (w.insertion + w.deletion) ≤ 2 * T ↔ _
  rw [min_le_iff, min_le_iff]
  constructor
  · rintro (h | h)
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · left; linarith
    · right; linarith

theorem bool_binary : BinaryAlphabet Bool := by
  intro a b hab c
  cases a <;> cases b <;> cases c <;> simp_all

end EditNormalization
