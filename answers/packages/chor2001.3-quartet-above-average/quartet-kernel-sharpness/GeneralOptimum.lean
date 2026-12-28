module

public import SharpFamily
public import RealizeRanks

@[expose] public section

namespace QuartetSharp

open Finset

variable {R B : ℕ}

def mergeIndex (r b : ℕ) : Fin r ⊕ Fin b → Fin (max r b)
  | .inl a => a.castLE (le_max_left _ _)
  | .inr a => a.castLE (le_max_right _ _)

theorem onto_index (r b : ℕ) : Function.Surjective (mergeIndex r b) := by
  intro c
  by_cases h : r≤b
  · have v : c.val < b := lt_of_lt_of_le c.isLt (max_le h le_rfl)
    exact ⟨.inr ⟨c.val,v⟩,Fin.ext rfl⟩
  · have v : c.val < r := lt_of_lt_of_le c.isLt (max_le le_rfl (le_of_not_ge h))
    exact ⟨.inl ⟨c.val,v⟩,Fin.ext rfl⟩

theorem score_by_rank {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {m : ℕ} (t : Binary (Option (A ⊕ B))) (rank : A ⊕ B → Fin m)
    (h : ∀ a b, treeQuartet a b t = relative (rank a).val (rank b).val) :
    actualScore t = agreementScore (rank ∘ Sum.inl) (rank ∘ Sum.inr) := by
  rw [actualScore,←score_requests]
  apply Finset.sum_congr rfl
  intro q _
  have eq : treeAccepts t q ↔ accepts (rank ∘ Sum.inl) (rank ∘ Sum.inr) q := by
    rcases q with ⟨a,b⟩ | (p | p)
    · simp only [treeAccepts,h,accepts,relative,Function.comp_apply]
      split_ifs <;> simp_all [Fin.ext_iff]
    · simp only [treeAccepts,h,accepts,relative,Fin.lt_def,Function.comp_apply]
      split_ifs <;> simp_all
    · simp only [treeAccepts,h,accepts,relative,Fin.lt_def,Function.comp_apply]
      split_ifs <;> simp_all
  simp only [mark,eq]

theorem self_ties {A C : Type*} [Fintype A] [LinearOrder C] (f : A → C)
    (inj : Function.Injective f) : tieCount f f = Fintype.card A := by
  classical
  simp [tieCount,mark,inj.eq_iff]

private theorem column_sum {r b : ℕ} (h : r ≤ b) (a : Fin r) :
    (∑ y : Fin b, mark (a.val = y.val)) = 1 := by
  have eq (y : Fin b) : a.val=y.val ↔ a.castLE h=y := by change (a.castLE h).val = y.val ↔ _; exact Fin.ext_iff.symm
  simp [mark,eq]

private theorem shared_ties (r b : ℕ) : (∑ x : Fin r, ∑ y : Fin b, mark (x.val=y.val)) =
    (min r b : ℕ) := by
  by_cases h : r ≤ b
  · simp [column_sum h, min_eq_left h]
  · have le := le_of_not_ge h
    rw [Finset.sum_comm]
    simpa only [eq_comm (a := (_ : ℕ))] using
      (show (∑ y : Fin b, ∑ x : Fin r, mark (y.val=x.val)) = (min r b : ℕ) by
        simp [column_sum le, min_eq_right le])

theorem aligned_score (r b : ℕ) : 2 * agreementScore (mergeIndex r b ∘ Sum.inl)
    (mergeIndex r b ∘ Sum.inr) = (r:ℤ)^2+(b:ℤ)^2-|(r:ℤ)-b| := by
  let red := mergeIndex r b ∘ Sum.inl
  let blue := mergeIndex r b ∘ Sum.inr
  have injR : Function.Injective red := by intro a c eq; exact Fin.ext (congrArg (fun v : Fin (max r b) => v.val) eq)
  have injB : Function.Injective blue := by intro a c eq; exact Fin.ext (congrArg (fun v : Fin (max r b) => v.val) eq)
  have eqR := strict_trichotomy red
  have eqB := strict_trichotomy blue
  rw [self_ties red injR,Fintype.card_fin] at eqR
  rw [self_ties blue injB,Fintype.card_fin] at eqB
  have mixed : tieCount red blue = (min r b : ℕ) := by
    simpa only [tieCount,red,blue,mergeIndex,Function.comp_apply,Fin.ext_iff,Fin.val_castLE] using
      shared_ties r b
  change 2*(tieCount red blue + strictCount red + strictCount blue) = _
  rw [mixed]
  by_cases le : r≤b
  · rw [min_eq_left le,abs_of_nonpos (by omega)]
    linarith
  · have le' := le_of_not_ge le
    rw [min_eq_right le',abs_of_nonneg (by omega)]
    linarith

theorem general_tree_identity (r b : ℕ) (t : Binary (Option (Fin r ⊕ Fin b))) (ht : validTree t) :
    ∃ s : Spine (Fin r ⊕ Fin b), Focus t s ∧
      2*actualScore t = (r:ℤ)^2+(b:ℤ)^2 -
        ∑ i, (fiberCount (position s ∘ Sum.inl) i - fiberCount (position s ∘ Sum.inr) i)^2 ∧
      2*actualScore t ≤ (r:ℤ)^2+(b:ℤ)^2-|(r:ℤ)-b| := by
  obtain ⟨s,hs⟩ := valid_focus ht
  let red : Fin r → Fin (height s+1) := fun a => position s (Sum.inl a)
  let blue : Fin b → Fin (height s+1) := fun a => position s (Sum.inr a)
  have eq : 2*actualScore t = (r:ℤ)^2+(b:ℤ)^2 -
        ∑ i, (fiberCount red i - fiberCount blue i)^2 := by
    rw [actual_score_eq hs]
    simpa only [Fintype.card_fin] using agreement_identity red blue
  refine ⟨s,hs,eq,?_⟩
  have fr : ∑ i, fiberCount red i = r := by simpa only [Fintype.card_fin] using fiber_total red
  have fb : ∑ i, fiberCount blue i = b := by simpa only [Fintype.card_fin] using fiber_total blue
  have upper := unbalanced_bound _ _ _ _ fr fb
  rw [score_identity _ _ _ _ fr fb,←eq] at upper
  exact upper

theorem balanced_tree_iff {r : ℕ} {t : Binary (Option (Fin r ⊕ Fin r))}
    {s : Spine (Fin r ⊕ Fin r)} (hs : Focus t s) :
    actualScore t = (r:ℤ)^2 ↔ ∀ i,
      fiberCount (position s ∘ Sum.inl) i = fiberCount (position s ∘ Sum.inr) i := by
  let red : Fin r → Fin (height s+1) := fun a => position s (.inl a)
  let blue : Fin r → Fin (height s+1) := fun a => position s (.inr a)
  have fr : ∑ i, fiberCount red i = r := by simpa only [Fintype.card_fin] using fiber_total red
  have fb : ∑ i, fiberCount blue i = r := by simpa only [Fintype.card_fin] using fiber_total blue
  have eq := agreement_identity red blue
  simp only [Fintype.card_fin] at eq
  have id := score_identity _ _ _ _ fr fb
  rw [actual_score_eq hs]
  change agreementScore red blue = (r:ℤ)^2 ↔ ∀ i, fiberCount red i = fiberCount blue i
  rw [← balanced_optimizers _ _ _ fr fb]
  constructor <;> intro h <;> linarith

/-- Exact optimum over phylogenetic trees, including arbitrary unequal colour counts. -/
theorem exact_optimum (r b : ℕ) :
    (∀ t : Binary (Option (Fin r ⊕ Fin b)), validTree t →
      2*actualScore t ≤ (r:ℤ)^2+(b:ℤ)^2-|(r:ℤ)-b|) ∧
    ∃ t : Binary (Option (Fin r ⊕ Fin b)), validTree t ∧
      2*actualScore t = (r:ℤ)^2+(b:ℤ)^2-|(r:ℤ)-b| := by
  constructor
  · intro t ht
    obtain ⟨_,_,_,ub⟩ := general_tree_identity r b t ht
    exact ub
  · obtain ⟨t,valid,ht⟩ := realize_ranks (mergeIndex r b) (onto_index r b)
    refine ⟨t,valid,?_⟩
    rw [score_by_rank t (mergeIndex r b) ht]
    exact aligned_score r b

end QuartetSharp
