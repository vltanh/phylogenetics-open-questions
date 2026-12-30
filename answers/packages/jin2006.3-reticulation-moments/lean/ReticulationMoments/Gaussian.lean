module

public import ReticulationMoments.Gram

set_option autoImplicit false

@[expose] public section

namespace ReticulationMoments.Proof

open MeasureTheory Finset

noncomputable section

variable {R I : Type} {X : I → Type}

variable {q : ℕ} (ν : ProbabilityMeasure Probability)

lemma eigen_action (v : Coeff (q+1)) (t : Probability)
    (eq : ∀ x, gram ν 1 v x = (t:ℝ) * gram ν 0 v x) (x : Coeff (q+1)) :
    gram ν 0 v x = polyVal x t * gram ν 0 v (powerVector 0) := by
  have aux (i : Fin (q+1)) :
      gram ν 0 v (powerVector i) = (t:ℝ)^i.val * gram ν 0 v (powerVector 0) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [gram_step,eq,ih]
      simp only [Fin.val_succ,Fin.val_castSucc,pow_succ]
      ring
  conv => lhs; rw [← decompose x]
  rw [map_sum]
  unfold polyVal
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,aux,mul_assoc]

theorem gaussian (d : ℕ) (pd : ∀ c : Coeff (d+1), c ≠ 0 → 0 < gram ν 0 c c) :
    ∃ (node : Fin (d+1) → Probability) (w : Fin (d+1) → ℝ),
      Function.Injective node ∧ (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      ∀ k : ℕ, k ≤ 2*d+1 → marginalMoment ν k = ∑ i, w i * (node i : ℝ)^k := by
  have hq : Module.finrank ℝ (Coeff (d+1)) = d+1 := by
    simp [Coeff]
  obtain ⟨v,t,orth,eig,g,b⟩ :=
    spectral_rule hq (gram ν 0) (gram ν 1) (gram_comm ν 0) (gram_comm ν 1)
      pd (gram_bounds ν)
  let c := fun i => gram ν 0 (v i) (powerVector 0)
  have ev (i) (x) : gram ν 0 (v i) x = polyVal x (t i) * c i := eigen_action ν _ _ (eig i) x
  have diag (i) : polyVal (v i) (t i) * c i = 1 := by
    rw [← ev,orth,ite_eq_left rfl]
  have nz (i) : c i ≠ 0 := right_ne_zero_of_mul (show polyVal (v i) (t i) * c i ≠ 0 by
    rw [diag]; exact one_ne_zero)
  have inj : Function.Injective t := by
    intro i j h
    by_contra ne
    have e := orth i j
    rw [ev,h,ite_eq_right ne] at e
    exact (mul_ne_zero (left_ne_zero_of_mul (show polyVal (v j) (t j) * c j ≠ 0 by
      rw [diag]; exact one_ne_zero)) (nz i)) e
  have rule (k : ℕ) (hk : k ≤ 2*d+1) :
      marginalMoment ν k = ∑ i, c i ^ 2 * (t i : ℝ)^k := by
    let u : Fin (d+1) := ⟨k/2,by omega⟩
    have val : u.val = k/2 := rfl
    rcases (show k = 0 + (u.val + u.val) ∨ k = 1 + (u.val + u.val) by omega) with e|e
    · rw [e,← gram_moment,g]
      apply sum_congr rfl
      intro i _
      rw [gram_comm ν 0 (powerVector u),ev,poly_basis,pow_add,pow_add,pow_zero]
      ring
    rw [e,← gram_moment,b]
    apply sum_congr rfl
    intro i _
    rw [gram_comm ν 0 (powerVector u),ev,poly_basis,pow_add,pow_add,pow_one]
    ring
  refine ⟨t, fun i => c i ^ 2, inj, fun i => sq_pos_of_ne_zero (nz i), ?_, rule⟩
  simpa [marginalMoment] using (rule 0 (Nat.zero_le _)).symm

end

end ReticulationMoments.Proof
