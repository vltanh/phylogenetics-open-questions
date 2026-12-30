module

public import NetworkMoments.Histograms
public import NetworkMoments.RowDefs

@[expose] public section

namespace NetworkMoments
open Finset
noncomputable section
variable {α κ τ ι ι' : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] [DecidableEq τ]

theorem average_tally (s : Finset ι) (t : Finset ι') (A : ι → Row α κ τ)
    (B : ι' → Row α κ τ) : average (tally s t A B) = contract s t A B := by
  have h (x : ι) (y : ι') :
      average (fun e => hit (A x) (B y) e) =
        if rowKey A x = rowKey B y then
          profileWeight (Fintype.card α) (rowKey A x).2 else 0 := by
    by_cases he : (A x).1 = (B y).1
    · simp only [hit, he, true_and, average_colour_match, colourProbability, rowKey,
        Prod.mk.injEq, profileWeight]
      split <;> simp_all
    · simp [hit, he, rowKey, average]
  unfold tally contract
  simp_rw [average_sum, h]
  exact histogram_contraction s t (rowKey A) (rowKey B)
    (fun k => profileWeight (Fintype.card α) k.2)

omit [DecidableEq α] [Fintype κ] in
theorem joint_tally (s : Finset ι) (t : Finset ι') (A : ι → Row α κ τ)
    (B : ι' → Row α κ τ) (e : Equiv.Perm α) :
    (tally s t A B e)^2 = tally (s ×ˢ s) (t ×ˢ t) (joint A) (joint B) e := by
  have h (x x' : ι) (y y' : ι') :
      hit (joint A (x,x')) (joint B (y,y')) e = hit (A x) (B y) e * hit (A x') (B y') e := by
    simp only [hit, joint, Prod.mk.injEq, forall_and]
    split_ifs <;> norm_num <;> tauto
  simp only [tally, sum_product, h, pow_two]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := t) (t := s)]

theorem variance_tally (s : Finset ι) (t : Finset ι') (A : ι → Row α κ τ)
    (B : ι' → Row α κ τ) :
    variance (tally s t A B) = jointContract s t A B - (contract s t A B)^2 := by
  rw [variance_eq_second_sub_square, average_tally]
  simp_rw [joint_tally]
  exact congrArg (fun r => r - (contract s t A B)^2)
    (average_tally (s ×ˢ s) (t ×ˢ t) (joint A) (joint B))

end
end NetworkMoments
