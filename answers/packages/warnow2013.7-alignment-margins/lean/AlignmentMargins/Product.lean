module
public import AlignmentMargins.Defs

@[expose] public section

open AlignmentMargins Finset Filter
namespace AlignmentMarginsProof

lemma prod_mass {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I]
    (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) :
    ∑ z : I → A, ∏ i, w i (z i) = 1 := by
  rw [← Fintype.prod_sum w]
  simp [hw]

private def exchange {I A : Type*} [DecidableEq I] (i : I) :
    ((I → A) × A) ≃ ((I → A) × A) where
  toFun z := (Function.update z.1 i z.2, z.1 i)
  invFun z := (Function.update z.1 i z.2, z.1 i)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

lemma prod_resample {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I]
    (w : I → A → ℝ) (i : I) (hw : ∑ a, w i a = 1) (F : (I → A) → ℝ) :
    (∑ z, (∏ j, w j (z j)) * F z) =
      ∑ z, (∏ j, w j (z j)) * ∑ a, w i a * F (Function.update z i a) := by
  let g := fun z : (I → A) × A => (∏ j, w j (z.1 j)) * w i z.2 * F z.1
  let h := fun z : (I → A) × A =>
    (∏ j, w j (z.1 j)) * (w i z.2 * F (Function.update z.1 i z.2))
  have eq : ∑ z, g z = ∑ z, h z := by
    apply Fintype.sum_equiv (exchange i)
    rintro ⟨z,a⟩
    simp only [g,h,exchange,Equiv.coe_fn_mk,Function.update_idem,Function.update_eq_self]
    rw [← mul_prod_erase _ _ (mem_univ i),
        ← mul_prod_erase _ (fun j => w j (Function.update z i a j)) (mem_univ i),
        Function.update_self]
    have : (∏ j ∈ univ.erase i, w j (Function.update z i a j)) =
        ∏ j ∈ univ.erase i, w j (z j) := by
      apply prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [this]
    ring
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
  simp only [g,h,← sum_mul,← mul_sum,hw,mul_one] at eq
  exact eq

lemma prod_coordinate {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I]
    (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (i : I) (f : A → ℝ) :
    (∑ z : I → A, (∏ j, w j (z j)) * f (z i)) = ∑ a, w i a * f a := by
  rw [prod_resample w i (hw i) (fun z => f (z i))]
  simp only [Function.update_self,← sum_mul,prod_mass w hw,one_mul]

/-- `thm:failure` A prescribed direction as a mixture of block types. -/
lemma box_mixture (q n : ℕ) (hq : 2 ≤ q) (target : Fin n → ℝ)
    (bounds : ∀ i, -1 ≤ target i ∧ target i ≤ 1 / (q - 1 : ℝ)) :
    ∃ weights : (Fin n → Bool) → ℝ,
      (∀ sigma, 0 ≤ weights sigma) ∧ (∑ sigma, weights sigma) = 1 ∧
      ∀ i, (∑ sigma, weights sigma * blockChange q (sigma i)) = target i := by
  have hq' : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
  let c : ℝ := 1 / (q-1:ℝ)
  have hc : 0 < c := div_pos one_pos (by linarith)
  let p := fun i => (target i + 1) / (1 + c)
  let w := fun i (b : Bool) => if b then p i else 1-p i
  have hw : ∀ i, ∑ b, w i b = 1 := by
    intro i
    simp [w]
  refine ⟨fun z => ∏ i, w i (z i), ?_, prod_mass w hw, ?_⟩
  · intro z
    apply prod_nonneg
    intro i _
    dsimp [w]
    split
    · exact div_nonneg (by linarith [(bounds i).1]) (by linarith)
    · apply sub_nonneg.mpr
      exact (div_le_one (by linarith : 0 < 1+c)).mpr (by linarith [show target i ≤ c from (bounds i).2])
  intro i
  rw [prod_coordinate w hw i (blockChange q)]
  simp only [Fintype.sum_bool,w,blockChange,ite_true,Bool.false_eq_true,ite_false]
  change p i * c + (1-p i)*(-1) = target i
  dsimp [p]
  field_simp
  ring

end AlignmentMarginsProof
