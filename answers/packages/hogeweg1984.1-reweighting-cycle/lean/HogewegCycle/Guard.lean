module
public import HogewegCycle.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HogewegCycle
open Finset
open scoped Classical

theorem rankBound {m n : ℕ} (f : Fin m → Fin n) (h : StrictMono f) (i : Fin m) :
    i.val ≤ (f i).val := by
  obtain _|m := m
  · exact Fin.elim0 i
  induction i using Fin.inductionOn with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have a := h (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih a)

theorem window {m n : ℕ} (f : Fin m → Fin n) (h : StrictMono f) (i : Fin m) :
    i.val ≤ (f i).val ∧ (f i).val + m ≤ i.val + n := by
  have r : StrictMono (fun j : Fin m => (f j.rev).rev) := by
    intro x y xy
    exact Fin.rev_lt_rev.mpr (h (Fin.rev_lt_rev.mpr xy))
  have l := rankBound _ r i.rev
  simp only [Fin.rev_rev,Fin.val_rev] at l
  exact ⟨rankBound f h i,by omega⟩

theorem guard_forces_alignment {L : ℕ} (v : ℕ) (variableSlots : Finset (Fin L))
    (score : Fin L → Fin L → ℚ) (gapCost : Matching L → ℚ)
    (guarded : GuardedScore v variableSlots score)
    (zero : gapCost (diagonal L) = 0)
    (positive : ∀ m, Ordered m → m ≠ diagonal L → 0 < gapCost m)
    {m : Matching L} (ordered : Ordered m) (different : m ≠ diagonal L) :
    alignmentScore score gapCost m < alignmentScore score gapCost (diagonal L) := by
  obtain ⟨sz,space,bounds,fixed,mixed⟩ := guarded
  let a := fun i => (m.get i).1
  let b := fun i => (m.get i).2
  have ha : StrictMono a := fun i j lt => (List.pairwise_iff_get.mp ordered i j lt).1
  have hb : StrictMono b := fun i j lt => (List.pairwise_iff_get.mp ordered i j lt).2
  have le : ∑ i, score (a i) (b i) ≤ ∑ j : Fin L, score j j := by
    by_cases big : m.length + v < L
    · have small : (m.length : ℚ) + variableSlots.card ≤ (L : ℚ) := by
        exact_mod_cast (show m.length + variableSlots.card ≤ L by omega)
      have one : ∑ i, score (a i) (b i) ≤ (m.length : ℚ) := by
        simpa using sum_le_sum (s := univ) (fun i _ => (bounds (a i) (b i)).2)
      have diag : (L : ℚ) ≤ ∑ j : Fin L, score j j + (variableSlots.card : ℚ) := by
        have h : ∑ j : Fin L, (1:ℚ) ≤
            ∑ j : Fin L, (score j j + if j ∈ variableSlots then (1:ℚ) else 0) := by
          refine sum_le_sum fun j _ => ?_
          split_ifs with h
          · linarith [(bounds j j).1]
          · simp [fixed j h]
        simpa [sum_add_distrib,sum_ite_mem] using h
      linarith
    calc
      _ ≤ ∑ i, score (a i) (a i) := by
        refine sum_le_sum fun i _ => ?_
        by_cases x : a i ∈ variableSlots
        · by_cases y : b i ∈ variableSlots
          · have qa := window _ ha i
            have qb := window _ hb i
            rcases lt_trichotomy (a i) (b i) with lt|eq|gt
            · have := space _ x _ y lt; omega
            · rw [eq]
            · have := space _ y _ x gt; omega
          · rw [mixed _ _ (.inl ⟨x,y⟩)]
            exact (bounds _ _).1
        · rw [fixed _ x]
          exact (bounds _ _).2
      _ = ∑ j ∈ univ.image a, score j j := by rw [sum_image ha.injective.injOn]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => (bounds _ _).1)
  have form : (m.map fun p => score p.1 p.2).sum = ∑ i, score (a i) (b i) := by
    conv_lhs => arg 1; arg 2; rw [← List.ofFn_get m]
    rw [List.map_ofFn,List.sum_ofFn]
    rfl
  unfold alignmentScore
  rw [form,zero,diagonal,← List.ofFn_id,List.map_ofFn,List.map_ofFn,List.sum_ofFn]
  exact (sub_lt_self _ (positive m ordered different)).trans_le (by simpa using le)

end HogewegCycle
