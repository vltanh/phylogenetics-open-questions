module

public import AnchoredCycle.OrderDefs
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Restrict

@[expose] public section

namespace AnchoredCycle.Sparse

open Finset
open scoped List
variable {α : Type*}

theorem sorted_subsequence [LinearOrder α] [Fintype α] (a b c : α) :
    [a,b,c] <+ (univ : Finset α).sort (· ≤ ·) ↔ a < b ∧ b < c := by
  let l := (univ : Finset α).sort (· ≤ ·)
  have hs : l.SortedLT := sortedLT_sort _
  constructor
  · intro h
    have hh := hs.pairwise.sublist h
    simp at hh
    exact ⟨hh.1.1, hh.2⟩
  · rintro ⟨hab, hbc⟩
    let p := fun i => decide (i ∈ [a,b,c])
    have hm : l.filter p = [a,b,c] := by
      have ht : [a,b,c].SortedLT := by
        apply List.Pairwise.sortedLT
        simp [hab,hbc,lt_trans hab hbc]
      apply List.SortedLT.eq_of_mem_iff (hs.pairwise.filter p).sortedLT ht
      intro x
      simp [l,p]
    exact hm ▸ (show l.filter p <+ l from List.filter_sublist)

theorem linearize [Fintype α] {f : α → ℚ} (hf : Function.Injective f) :
    ∃ l : List α, l.Nodup ∧ (∀ a, a ∈ l) ∧
      ∀ a b c, Between l ⟨a,b,c⟩ ↔ middle (f a) (f b) (f c) := by
  let _ : LinearOrder α := LinearOrder.lift' f hf
  refine ⟨univ.sort (· ≤ ·), sort_nodup _ _, by simp, ?_⟩
  intro a b c
  exact or_congr (sorted_subsequence a b c) (sorted_subsequence c b a)

/-- `lem:rank` Injective rational ranks linearize with the same middle choices. -/
theorem order_of_fit [Fintype α] {f : α → ℚ} {s : Color → α → α} {F : Finset α}
    (hi : Function.Injective f) (h : Fits s F f) :
    ∃ l, Reads s F l ∧ ∀ a b c, Between l ⟨a,b,c⟩ ↔ middle (f a) (f b) (f c) := by
  obtain ⟨l,hn,ha,hm⟩ := linearize hi
  exact ⟨l, ⟨hn,ha, fun i hr => (hm _ _ _).mpr (h i hr)⟩, hm⟩

theorem outside [Fintype α] : ∃ f : α → ℚ, Function.Injective f ∧ ∀ x, 10 ≤ f x := by
  refine ⟨fun a => ((Fintype.equivFin α a).val : ℚ) + 10, ?_, ?_⟩
  · intro a b he
    apply (Fintype.equivFin α).injective
    exact Fin.ext (by exact_mod_cast add_right_cancel he)
  · intro a
    simp

theorem small_ranks [Fintype α] {β : Type*} {p : β → α} {v : β → ℚ}
    (hp : Function.Injective p) (hv : Function.Injective v) (hl : ∀ i, v i < 10 ∧ v i ≠ 0) :
    ∃ f : α → ℚ, Function.Injective f ∧ (∀ i, f (p i) = v i) ∧ ∀ x, f x ≠ 0 := by
  obtain ⟨j,hj,hs⟩ := outside (α := α)
  refine ⟨Function.extend p v j, hp.extend_of_disjoint hv hj ?_, hp.extend_apply v j, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨a, he⟩
    exact (hl i).1.not_ge (he ▸ hs a)
  · intro x
    by_cases h : ∃ i, p i = x
    · obtain ⟨i,rfl⟩ := h
      rw [hp.extend_apply]
      exact (hl i).2
    · rw [Function.extend_apply' _ _ _ h]
      exact ne_of_gt ((show (0:ℚ) < 10 by norm_num).trans_le (hs x))

variable [Fintype α] [DecidableEq α] {f : α → ℚ}

theorem update_injective (hf : Function.Injective f) (x : α) {r : ℚ}
    (hr : r ∉ univ.image f) : Function.Injective (Function.update f x r) := by
  have h (a : α) : f a ≠ r := fun e => hr (mem_image.mpr ⟨a, mem_univ _,e⟩)
  intro a b he
  by_cases ha : a = x <;> by_cases hb : b = x
  · exact ha.trans hb.symm
  · simp [ha, hb, (h b).symm] at he
  · simp [ha, hb, h a] at he
  · exact hf (by simpa [ha,hb] using he)

end AnchoredCycle.Sparse
