module
public import AlignmentMargins.Moments

@[expose] public section

open AlignmentMargins Finset Filter
namespace AlignmentMarginsProof

lemma model_step_pos {q : ℕ} (hq : 2 ≤ q) {θ : ℝ} (hθ : 0 ≤ θ) (h : θ < 1)
    (a b : Fin q) : 0 < equalInput θ a b := by
  apply add_pos_of_nonneg_of_pos
  · split <;> linarith
  · exact div_pos (by linarith) (by exact_mod_cast (show 0 < q by omega))

lemma model_step_lower {q : ℕ} (hq : 2 ≤ q) {θ : ℝ} (hθ : 0 ≤ θ) (h : θ ≤ 1/2)
    (a b : Fin q) : 1 / (2*q:ℝ) ≤ equalInput θ a b := by
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  unfold equalInput
  apply le_add_of_nonneg_of_le
  · split <;> linarith
  field_simp
  linarith

/-- `thm:failure` All pattern masses are nonnegative. -/
lemma model_nonneg {n q : ℕ} (hq : 2 ≤ q) (M : Model n) (x : Fin n → Fin q) :
    0 ≤ siteMass M x := by
  apply sum_nonneg
  intro z _
  split
  · apply mul_nonneg (by positivity)
    apply prod_nonneg
    intro v _
    split
    · exact zero_le_one
    · exact (model_step_pos hq (M.positive v).le (M.belowOne v) _ _).le
  · exact le_rfl

/-- `thm:failure` A uniform positive lower bound when all branch correlations are at most one half. -/
lemma model_lower {n q : ℕ} (hq : 2 ≤ q) (M : Model n) (h : ∀ v, M.theta v ≤ 1/2)
    (x : Fin n → Fin q) : 1/(q:ℝ) * (1/(2*q:ℝ))^M.k ≤ siteMass M x := by
  classical
  have : NeZero q := ⟨by omega⟩
  let witness := Function.extend M.tip x (fun _ => (0 : Fin q))
  unfold siteMass
  refine le_trans ?_ (single_le_sum ?_ (mem_univ witness))
  · have hw : ∀ i, witness (M.tip i) = x i := M.tip.injective.extend_apply _ _
    rw [ite_eq_left hw]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have card : (1/(2*q:ℝ))^M.k = ∏ _ : Fin M.k, (1/(2*q:ℝ)) := by simp
    rw [card]
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro v _
    split
    · have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
      exact (div_le_one (by positivity : (0:ℝ) < 2*q)).mpr (by linarith)
    · exact model_step_lower hq (M.positive v).le (h v) _ _
  intro z _
  split
  · apply mul_nonneg (by positivity)
    apply prod_nonneg
    intro v _
    split
    · exact zero_le_one
    · exact (model_step_pos hq (M.positive v).le (M.belowOne v) _ _).le
  · exact le_rfl

noncomputable def mismatchBit {n q : ℕ} (i j : Fin n) (x : Fin n → Fin q) : ℝ :=
  if x i ≠ x j then 1 else 0

/-- `thm:predict` Expected mismatch for a pair in the equal-input model. -/
lemma mismatch_moment {n q : ℕ} (hq : 2 ≤ q) (M : Model n) (i j : Fin n) :
    ∑ x : Fin n → Fin q, siteMass M x * mismatchBit i j x =
      ((q - 1 : ℝ) / q) * (1 - corr M i j) := by
  have h' : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have h (x : Fin n → Fin q) :
      mismatchBit i j x = ((q - 1 : ℝ) / q) * (1 - score (x i) (x j)) := by
    unfold mismatchBit score
    split
    · field_simp; ring
    · next hx => rw [ite_eq_left (not_not.mp hx)]; ring
  simp_rw [h, mul_left_comm (siteMass M _) ((q - 1 : ℝ) / q),mul_sub,mul_one]
  rw [sum_sub_distrib,← mul_sum,← mul_sum,model_mass hq,pair_moment hq,mul_one]

end AlignmentMarginsProof
