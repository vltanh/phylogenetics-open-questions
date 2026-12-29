module

public import NetworkMoments.Local

@[expose] public section

namespace NetworkMoments
open Finset
open scoped symmDiff
noncomputable section

theorem tag_difference {ι τ : Type*} [DecidableEq ι] [DecidableEq τ]
    (s : Finset ι) (A B : ι → τ) :
    (s.image (fun i => (i, A i)) \ s.image (fun i => (i, B i))).card =
      (s.filter (fun i => A i ≠ B i)).card := by
  have h : s.image (fun i => (i, A i)) \ s.image (fun i => (i, B i)) =
      (s.filter (fun i => A i ≠ B i)).image (fun i => (i, A i)) := by
    ext ⟨i,x⟩
    simp [ne_eq]
    grind
  rw [h, card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq)]

theorem trinet_identity {α τ : Type*} [DecidableEq α] [DecidableEq τ]
    (s : Finset (Fin 3 → α)) (A B : (Fin 3 → α) → τ) (e : Equiv.Perm α) :
    ((s.image (fun u => (u, A u)) ∆
      s.image (fun u => (u, B (e.symm ∘ u)))).card : ℚ) = localDistance s A B e := by
  let C (u : Fin 3 → α) := B (e.symm ∘ u)
  change ((s.image (fun u => (u,A u)) ∆ s.image (fun u => (u,C u))).card : ℚ) = _
  rw [symmDiff_def, card_union_of_disjoint, tag_difference, tag_difference]
  · simp only [card_filter, Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, ← Finset.sum_add_distrib, localDistance]
    refine Finset.sum_congr rfl ?_
    intro u _
    by_cases h : A u = C u
    · simp [← show C u = B (e.symm ∘ u) from rfl, h]
    · change _ = if A u = C u then _ else _
      norm_num [h, Ne.symm h]
  · exact disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1)

end
end NetworkMoments
