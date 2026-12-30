module

public import NetworkMoments.Rows

@[expose] public section

namespace NetworkMoments
open Finset
noncomputable section
variable {α I τ : Type*} [Fintype I] [DecidableEq I] [DecidableEq α]

omit [DecidableEq I] in
theorem marks_match (u v : I → α) (e : Equiv.Perm α) :
    (∀ a, marks u (e a) = marks v a) ↔ v = e.symm ∘ u := by
  constructor
  · intro h
    funext i
    have hi : i ∈ marks u (e (v i)) := by rw [h]; simp [marks]
    exact e.eq_symm_apply.mpr (mem_filter.mp hi).2.symm
  · rintro rfl a
    ext i
    simp [marks, Equiv.symm_apply_eq]

variable [Fintype α] [DecidableEq τ]

theorem local_affine (s : Finset (I → α)) (A B : (I → α) → τ) (e : Equiv.Perm α) :
    localDistance s A B e =
      2 * s.card + (-2) * tally s univ (displayRow A) (displayRow B) e := by
  have h (u : I → α) :
      (∑ v, hit (displayRow A u) (displayRow B v) e) =
      if A u = B (e.symm ∘ u) then 1 else 0 := by
    simp only [hit, displayRow, marks_match]
    rw [Finset.sum_eq_single (e.symm ∘ u)]
    · simp
    · intro v _ hne
      simp [hne]
    · simp
  unfold localDistance tally
  simp_rw [h]
  rw [show 2 * (s.card : ℚ) = ∑ _u ∈ s, (2 : ℚ) by simp [mul_comm],
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro u _
  split <;> norm_num

theorem local_mean (s : Finset (I → α)) (A B : (I → α) → τ) :
    average (localDistance s A B) =
      2 * s.card - 2 * contract s univ (displayRow A) (displayRow B) := by
  have h := funext (local_affine s A B)
  rw [h, average_affine, average_tally]
  ring

theorem local_variance (s : Finset (I → α)) (A B : (I → α) → τ) :
    variance (localDistance s A B) =
      4 * (jointContract s univ (displayRow A) (displayRow B) -
        (contract s univ (displayRow A) (displayRow B))^2) := by
  have h := funext (local_affine s A B)
  rw [h, variance_affine, variance_tally]
  norm_num

end
end NetworkMoments
