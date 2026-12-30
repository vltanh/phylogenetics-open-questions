module

public import MultiParent.CladeDefs
public import MultiParent.Tree

@[expose] public section
namespace MultiParent

noncomputable section

open scoped BigOperators

variable {I : Type*} [DecidableEq I]

theorem shared_symm (F : Finset (Finset I)) (w : Finset I → ℝ) (i j : I) :
    shared F w i j = shared F w j i := by
  apply Finset.sum_congr rfl
  intro A _
  simp only [and_comm]

theorem shared_nonneg (F : Finset (Finset I)) (w : Finset I → ℝ)
    (hw : ∀ A ∈ F, 0 ≤ w A) (i j : I) : 0 ≤ shared F w i j := by
  apply Finset.sum_nonneg
  intro A ha
  split
  · exact hw A ha
  · exact le_rfl

theorem shared_le (F : Finset (Finset I)) (w : Finset I → ℝ)
    (hw : ∀ A ∈ F, 0 ≤ w A) (i j k l : I)
    (h : ∀ A ∈ F, i ∈ A → j ∈ A → k ∈ A ∧ l ∈ A) :
    shared F w i j ≤ shared F w k l := by
  apply Finset.sum_le_sum
  intro A ha
  split
  · rename_i he
    rw [ite_eq_left (h A ha he.1 he.2)]
  · split
    · exact hw A ha
    · exact le_rfl

theorem shared_nested (F : Finset (Finset I)) (w : Finset I → ℝ)
    (hf : Laminar F) (hw : ∀ A ∈ F, 0 ≤ w A) (i j k : I) :
    min (shared F w i j) (shared F w j k) ≤ shared F w i k := by
  by_cases h : ∃ A ∈ F, i ∈ A ∧ j ∈ A ∧ k ∉ A
  · obtain ⟨A,ha,hi,hj,hk⟩ := h
    apply (min_le_right _ _).trans
    apply shared_le _ _ hw
    intro B hb hj' hk'
    rcases hf A ha B hb j hj hj' with hs|hs
    · exact ⟨hs hi,hk'⟩
    · exact False.elim (hk (hs hk'))
  · apply (min_le_left _ _).trans
    apply shared_le _ _ hw
    intro A ha hi hj
    exact ⟨hi, Classical.byContradiction fun hk => h ⟨A,ha,hi,hj,hk⟩⟩

theorem clade_overlap (F : Finset (Finset I)) (w : Finset I → ℝ) (i j : I) :
    overlap (cladeCore F w) i j = shared F w i j := by
  simp only [overlap, cladeCore]
  ring

/-- Nonnegative weighted clades of a rooted tree satisfy the overlap condition. -/
theorem clade_tree (F : Finset (Finset I)) (w : Finset I → ℝ)
    (hf : Laminar F) (hw : ∀ A ∈ F, 0 ≤ w A) : TreeCore (cladeCore F w) := by
  have hi (i j : I) := shared_le F w hw i j i i (fun _ _ h _ => ⟨h,h⟩)
  have hj (i j : I) := shared_le F w hw i j j j (fun _ _ _ h => ⟨h,h⟩)
  refine ⟨⟨?_,?_,le_rfl,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · exact fun i => shared_nonneg F w hw i i
  · exact fun _ => le_rfl
  · intro i
    simp only [ground,cladeCore]
    ring
  · intro i j
    simp only [ground,cladeCore,shared_symm F w j i]
    ring
  · intro i j
    simp only [ground,cladeCore]
    linarith [hi i j,hj i j]
  · intro i j
    simp only [ground,cladeCore]
    linarith [shared_nonneg F w hw i j]
  · intro i j
    simp only [ground,cladeCore]
    linarith [hi i j]
  · intro i j k
    have h := shared_nested F w hf hw j i k
    rw [shared_symm F w j i] at h
    simp only [ground,cladeCore]
    rcases min_le_iff.mp h with h|h
    · linarith [hi i k]
    · linarith [hi i j]
  · intro i j k _ _ _
    simp only [clade_overlap]
    exact shared_nested F w hf hw i j k

end

end MultiParent
