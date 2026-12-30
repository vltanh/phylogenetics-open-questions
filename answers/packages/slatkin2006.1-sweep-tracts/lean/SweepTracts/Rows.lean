module

public import SweepTracts.SelectionDefs
public import SweepTracts.Neutral

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype A] [DecidableEq I]

theorem spaces_append (r s : List (A → I)) : spaces (r ++ s) = spaces r ∪ spaces s := by
  simp [spaces,Finset.union_biUnion]

theorem spaces_cons (j : A → I) (s : List (A → I)) :
    spaces (j::s) = rowSet j ∪ spaces s := by
  simp [spaces]

theorem spaces_iff (i : I) (s : List (A → I)) :
    i ∈ spaces s ↔ ∃ j ∈ s, ∃ a, j a = i := by
  simp [spaces,rowSet]

theorem spaces_mem (s : List (A → I)) (j : A → I) (h : j ∈ s) (a : A) :
    j a ∈ spaces s := by
  exact (spaces_iff _ _).mpr ⟨j,h,a,rfl⟩

variable (w : I → A → ℝ) (σ : A → Bool) (last : I) (ρ : List (RootRows A I))

theorem branch_disjoint (S : Finset I) (s : List (A → I))
    (h : branchValid w σ last ρ S s) : Disjoint S (spaces s) := by
  induction s generalizing S with
  | nil => simp [spaces]
  | cons j s ih =>
    rw [branchValid] at h
    rw [spaces_cons,Finset.disjoint_union_right]
    exact ⟨h.2.1,(Finset.disjoint_union_left.mp (ih _ h.2.2)).1⟩

theorem branch_peel (S : Finset I) (r s : List (A → I))
    (h : branchValid w σ last ρ S (r ++ s)) :
    branchValid w σ last ρ (S ∪ spaces r) s := by
  induction r generalizing S with
  | nil => simpa [spaces] using h
  | cons j r ih =>
    rw [List.cons_append,branchValid] at h
    rw [spaces_cons,← Finset.union_assoc]
    exact ih _ h.2.2

theorem branch_uniform (S : Finset I) (s : List (A → I))
    (h : branchValid w σ last ρ S s) (i : I) (hi : i ∈ spaces s) :
    ∀ a, w i a = uniformCell A := by
  induction s generalizing S with
  | nil => simp [spaces] at hi
  | cons j s ih =>
    rw [branchValid] at h
    rw [spaces_cons,Finset.mem_union] at hi
    rcases hi with h' | h'
    · exact row_uniform w j h.1 _ h'
    · exact ih _ h.2.2 h'

theorem separated_parts (S : Finset I) (r s t : List (A → I))
    (h : branchValid w σ last ρ S (r ++ s ++ t)) :
    Disjoint (spaces r) (spaces s) ∧ Disjoint (spaces t) (spaces s) ∧ Disjoint S (spaces s) := by
  rw [List.append_assoc] at h
  have h₁ := branch_peel w σ last ρ S r _ h
  have hd₁ := branch_disjoint w σ last ρ _ _ h₁
  rw [spaces_append,Finset.disjoint_union_left,Finset.disjoint_union_right,
    Finset.disjoint_union_right] at hd₁
  have hd₂ := branch_disjoint w σ last ρ _ _ (branch_peel w σ last ρ _ s _ h₁)
  exact ⟨hd₁.2.1,(Finset.disjoint_union_left.mp hd₂).2.symm,hd₁.1.1⟩

theorem root_replace (v : I → A → ℝ) (S : Finset I)
    (h : rootValid w σ last S ρ) (hv : ∀ i ∉ S, v i = w i) : rootValid v σ last S ρ := by
  induction ρ generalizing S with
  | nil =>
    rw [rootValid] at h ⊢
    exact ⟨h.1, by simpa only [fairVote,hv _ h.1] using h.2⟩
  | cons j ρ ih =>
    obtain ⟨j,k⟩ := j
    rw [rootValid] at h ⊢
    obtain ⟨hj,hk,hvote,hd,ht⟩ := h
    have he (i : I) (hi : i ∈ insert k (rowSet j)) :=
      hv i (fun h => Finset.disjoint_left.mp hd h hi)
    have hj' : uniformRows v j := ⟨hj.1,fun a b => by
      rw [he _ (Finset.mem_insert_of_mem (own_row j a)), hj.2]⟩
    refine ⟨hj',hk,?_,hd,ih _ ht ?_⟩
    · simpa only [fairVote,he _ (Finset.mem_insert_self ..)] using hvote
    · exact fun i hi => hv i (fun hm => hi (Finset.mem_union_left _ hm))

theorem branch_replace (v : I → A → ℝ) (S : Finset I) (s : List (A → I))
    (h : branchValid w σ last ρ S s)
    (hv : ∀ i ∉ spaces s, v i = w i) : branchFree v σ last ρ S s := by
  have aux : ∀ R : Finset I, ∀ r, branchValid w σ last ρ R r →
      (∀ i ∉ R ∪ spaces r, v i = w i) → branchFree v σ last ρ R r := by
    intro R r hw h'
    induction r generalizing R with
    | nil =>
      simp [spaces] at h'
      exact root_replace w σ last ρ v R hw h'
    | cons j r ih =>
      rw [branchValid] at hw
      rw [spaces_cons,← Finset.union_assoc] at h'
      exact ⟨hw.1.1,hw.2.1,ih _ hw.2.2 h'⟩
  exact aux S s h (fun i hi => hv i (fun hm => hi (Finset.mem_union_right _ hm)))

end SweepTracts
