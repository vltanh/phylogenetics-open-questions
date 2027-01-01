module

public import EditRadius.Distance

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Lemma 30** (`lem:ties`). Equality of the weighted mean and the upper cost forces the same cost for every placement. -/
theorem same_cost {A : Type} [Fintype A] [Nonempty A] (Z : A → Word)
    (d : A → A → ℕ) (g w : A → ℕ) (law : rounds d g w)
    (near : ∀ c e, lev (Z c) (Z e) ≤ d c e)
    (T Y : Word) (placement : ∀ c, lev Y (Z c) ≤ g c) :
    let B := upperCost Z g T
    let M := bill w (fun e => lev T (Z e))
    lev T Y ≤ B ∧ M ≤ mass w * B ∧
      (M = mass w * B → lev T Y = B) := by
  obtain ⟨c,hc⟩ := Nat.sInf_mem (Set.range_nonempty fun a => lev T (Z a) + g a)
  change lev T (Z c) + g c = upperCost Z g T at hc
  dsimp only
  rw [← hc]
  have direct : lev T Y ≤ lev T (Z c) + g c := by
    have t := lev_triangle T (Z c) Y
    rw [lev_symm (Z c) Y] at t
    exact t.trans (Nat.add_le_add_left (placement c) _)
  let cost := fun e => lev T (Z e)
  let bound := fun e => lev T (Z c) + d c e
  have term (e : A) (_ : e ∈ univ) : w e * cost e ≤ w e * bound e :=
    Nat.mul_le_mul_left _ ((lev_triangle T (Z c) (Z e)).trans (Nat.add_le_add_left (near c e) _))
  have price : bill w bound = mass w * lev T (Z c) + bill w (d c) := by
    simp only [bill,bound,mul_add,sum_add_distrib,← sum_mul,mass]
  have low : bill w cost ≤ bill w bound := sum_le_sum term
  have high : bill w bound ≤ mass w * (lev T (Z c) + g c) := by
    rw [price,mul_add]
    exact Nat.add_le_add_left (law.2 c).1 _
  refine ⟨direct,low.trans high,fun eq => ?_⟩
  have tight : bill w cost = bill w bound := le_antisymm low (high.trans eq.ge)
  have roundEq : bill w (d c) = mass w * g c := by
    have h := tight.symm.trans eq
    rw [price,mul_add] at h
    exact Nat.add_left_cancel h
  obtain ⟨e,he,opposite⟩ := (law.2 c).2 roundEq
  have edge : lev T (Z e) = lev T (Z c) + d c e :=
    Nat.eq_of_mul_eq_mul_left he ((sum_eq_sum_iff_of_le term).mp tight e (mem_univ e))
  rw [opposite,← add_assoc] at edge
  have through := (lev_triangle T Y (Z e)).trans (Nat.add_le_add_left (placement e) _)
  exact le_antisymm direct (Nat.le_of_add_le_add_right (edge.ge.trans through))

end EditRadius
