module

public import EditRadius.Powers

@[expose] public noncomputable section

namespace EditRadius

open Finset

private theorem joint_mass {ι A : Type} [Fintype ι] [Fintype A] [DecidableEq ι]
    (w : ι → A → ℕ) : mass (jointMass w) = ∏ i, mass (w i) :=
  (Fintype.prod_sum w).symm

private theorem coordinate_bill {ι A : Type} [Fintype ι] [Fintype A] [DecidableEq ι]
    (w : ι → A → ℕ) (i : ι) (q : A → ℕ) :
    bill (jointMass w) (fun e => q (e i)) =
      bill (w i) q * ∏ j ∈ univ.erase i, mass (w j) := by
  let z := fun j a => w j a * (if j = i then q a else 1)
  have price : bill (jointMass w) (fun e => q (e i)) = mass (jointMass z) := by
    apply sum_congr rfl
    intro e _
    simp only [jointMass,z,prod_mul_distrib]
    simp
  rw [price,joint_mass,← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp [mass,z,bill]
  apply prod_congr rfl
  intro j hj
  simp [mass,z,(mem_erase.mp hj).1]

/-- **Lemma 29** (`lem:joint`). Products preserve the rounding inequality and the equality witness. -/
theorem joint_weights {ι A : Type} [Fintype ι] [Fintype A] [DecidableEq ι]
    (d : ι → A → A → ℕ) (g w : ι → A → ℕ)
    (h : ∀ i, rounds (d i) (g i) (w i)) :
    mass (jointMass w) = ∏ i, mass (w i) ∧
    rounds (travel d) (penalty g) (jointMass w) := by
  refine ⟨joint_mass w,?_,?_⟩
  · rw [joint_mass]
    exact prod_pos fun i _ => (h i).1
  intro c
  let others (i : ι) := ∏ j ∈ univ.erase i, mass (w j)
  have price : bill (jointMass w) (travel d c) =
      ∑ i, bill (w i) (d i (c i)) * others i := by
    unfold bill travel
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => coordinate_bill w i (d i (c i))
  have total : mass (jointMass w) * penalty g c =
      ∑ i, mass (w i) * g i (c i) * others i := by
    rw [joint_mass,penalty,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [← mul_prod_erase _ _ hi,Nat.mul_right_comm]
  have bound (i : ι) (_ : i ∈ univ) :
      bill (w i) (d i (c i)) * others i ≤ mass (w i) * g i (c i) * others i :=
    Nat.mul_le_mul_right _ ((h i).2 (c i)).1
  rw [price,total]
  refine ⟨sum_le_sum bound,fun eq => ?_⟩
  have endpoint (i : ι) : ∃ a, 0 < w i a ∧ d i (c i) a = g i (c i) + g i a := by
    have pos : 0 < others i := prod_pos fun j _ => (h j).1
    have tight := (sum_eq_sum_iff_of_le bound).mp eq i (mem_univ i)
    exact ((h i).2 (c i)).2 (Nat.eq_of_mul_eq_mul_right pos tight)
  choose e pos matchCost using endpoint
  refine ⟨e,prod_pos fun i _ => pos i,?_⟩
  simp only [travel,penalty,matchCost,sum_add_distrib]

end EditRadius
