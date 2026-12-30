module

public import RateMoment.GridDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

variable {I : Type*} [Fintype I]

theorem flat_positive [DecidableEq I] (b : I → Bool) : 0 < flat b := by
  unfold flat
  positivity

theorem flat_total (I : Type*) [Fintype I] [DecidableEq I] : ∑ b : I → Bool, flat b = 1 := by
  simp [flat]

omit [Fintype I] in
def complement (I : Type*) : (I → Bool) ≃ (I → Bool) where
  toFun b := fun i => !(b i)
  invFun b := fun i => !(b i)
  left_inv := by intro b; funext i; simp
  right_inv := by intro b; funext i; simp

variable [Nonempty I]

theorem grid_pair (δ : ℝ) (b : I → Bool) :
    gridRate δ b + gridRate δ (complement I b) = 2 := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := by positivity
  unfold gridRate
  rw [← Finset.sum_add_distrib]
  have he (i : I) : stepRate (Fintype.card I) δ (b i) +
      stepRate (Fintype.card I) δ (complement I b i) = 2 / Fintype.card I := by
    cases hb : b i <;> simp [stepRate, complement, hb, letter] <;> ring
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem flat_mean (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] (δ : ℝ) :
    ∑ b : I → Bool, flat b * gridRate δ b = 1 := by
  let V := fun b : I → Bool => flat b * gridRate δ b
  have h : (∑ b, V b) = ∑ b, V (complement I b) :=
    (Fintype.sum_equiv (complement I) _ _ (fun _ => rfl)).symm
  have h2 : (∑ b, V b) + (∑ b, V (complement I b)) = 2 := by
    rw [← Finset.sum_add_distrib]
    have he (b : I → Bool) : V b + V (complement I b) = flat b * 2 := by
      change flat b * gridRate δ b + flat b * gridRate δ (complement I b) = _
      rw [← mul_add, grid_pair]
    simp only [he, ← Finset.sum_mul, flat_total, one_mul]
  change (∑ b, V b) = 1
  linarith

theorem grid_bounds {δ : ℝ} (hδ : 0 < δ) (b : I → Bool) :
    1 - δ ≤ gridRate δ b ∧ gridRate δ b ≤ 1 + δ := by
  have hn : 0 < (Fintype.card I : ℝ) := by positivity
  have hu (i : I) : (1-δ) / Fintype.card I ≤ stepRate (Fintype.card I) δ (b i) ∧
      stepRate (Fintype.card I) δ (b i) ≤ (1+δ) / Fintype.card I := by
    unfold stepRate
    constructor <;> apply div_le_div_of_nonneg_right _ hn.le <;>
      cases b i <;> simp [letter] <;> linarith
  have he (a : ℝ) : (∑ _ : I, a / Fintype.card I) = a := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  exact ⟨(he _).symm.trans_le (Finset.sum_le_sum (fun i _ => (hu i).1)),
    (Finset.sum_le_sum fun i _ => (hu i).2).trans_eq (he _)⟩

theorem grid_law [DecidableEq I] {M δ : ℝ} (hδ : 0 < δ) (hu : δ < 1) (hM : (1+δ)^2 < M)
    (w : (I → Bool) → ℝ) (hw : ∀ b, 0 < w b) (ht : ∑ b, w b = 1)
    (hm : ∑ b, w b * gridRate δ b = 1) :
    ∃ μ : RateLaw (I → Bool), μ.weight = w ∧ μ.rate = gridRate δ ∧
      Positive μ ∧ secondMoment μ < M := by
  have hr (b : I → Bool) : 0 < gridRate δ b :=
    (sub_pos.mpr hu).trans_le (grid_bounds hδ b).1
  let μ : RateLaw (I → Bool) := ⟨w,gridRate δ,fun b => (hw b).le,fun b => (hr b).le,ht,hm⟩
  refine ⟨μ,rfl,rfl,fun b _ => hr b,?_⟩
  calc
    secondMoment μ ≤ ∑ b, w b * (1+δ)^2 := Finset.sum_le_sum (fun b _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr b).le (grid_bounds hδ b).2 _) (hw b).le)
    _ < M := by rw [← Finset.sum_mul,ht,one_mul]; exact hM

theorem grid_width {M : ℝ} (hm : 1 < M) : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ (1+δ)^2 < M := by
  let δ := min ((M-1)/4) (1/2)
  have hp : 0 < δ := lt_min (by linarith) (by norm_num)
  have hu : δ ≤ 1/2 := min_le_right _ _
  exact ⟨δ,hp,by linarith,by nlinarith [show δ ≤ (M-1)/4 from min_le_left _ _]⟩

end RateMoment
