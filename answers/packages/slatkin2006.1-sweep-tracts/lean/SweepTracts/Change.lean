module

public import SweepTracts.Triangle
public import SweepTracts.Tie

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
variable (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
variable (σ : A → Bool) (ℓ : I) (hℓ : fairVote w σ ℓ)
variable (S : Finset I) (hs : ℓ ∉ S)

omit [Fintype I] in
theorem change_split (i j k : I) (h : distinct i j k) (x : I → A) :
    change σ i j k ℓ x =
      signal (triangle i j k) (weights i j) x + collision i j k x * tie σ ℓ x := by
  unfold change
  rw [triplet_split]
  simp [signal,triangle,weights,h.1,h.1.symm,h.2.2,h.2.2.symm, collision,tie,vote]
  ring

include hs in
omit [Fintype I] in
private theorem change_decomp (i j k : I) (h : distinct i j k)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (x y : I → A) :
    change σ i j k ℓ (splice S x y) =
      signal (triangle i j k) (weights i j) x + collision i j k x * tie σ ℓ y := by
  rw [change_split σ ℓ i j k h]
  simp [signal,triangle,weights,h.1,h.1.symm,h.2.2,h.2.2.symm,
    splice,hi,hj,hk,hs,pairContrast,together,collision,tie]

include hw hs hℓ in
private theorem change_inner (i j k : I) (h : distinct i j k)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (x : I → A) :
    mean (productLaw w) (fun y => change σ i j k ℓ (splice S x y)) =
      signal (triangle i j k) (weights i j) x := by
  simp_rw [change_decomp σ ℓ S hs i j k h hi hj hk x]
  have hzero := tie_mean w hw σ ℓ hℓ
  unfold mean at hzero ⊢
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, product_mass w hw, one_mul]
  simp_rw [mul_left_comm (productLaw w _) (collision ..), ← Finset.mul_sum, hzero, mul_zero, add_zero]

include hw hs hℓ in
theorem change_mean (i j k : I) (h : distinct i j k)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hl : legal w (triangle i j k)) :
    mean (productLaw w) (change σ i j k ℓ) = 0 := by
  rw [mean_splice w hw S]
  simp_rw [change_inner w hw σ ℓ hℓ S hs i j k h hi hj hk]
  exact signal_mean w hw _ _ hl

include hw hs hℓ in
/-- `lem:changes` Joint root increment including retained ties. -/
theorem change_product (d : ℝ) (hn : ∀ i a, 0 ≤ w i a) (hd : 0 ≤ d)
    (i j k i' j' k' : I) (h : distinct i j k) (h' : distinct i' j' k')
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hi' : i' ∈ S) (hj' : j' ∈ S) (hk' : k' ∈ S) :
    both w d (change σ i j k ℓ) (change σ i' j' k' ℓ) =
      both w d (signal (triangle i j k) (weights i j))
        (signal (triangle i' j' k') (weights i' j')) +
      Real.exp (-d) * (2/9) * both w d (collision i j k) (collision i' j' k') := by
  rw [both_decompose w d hw hn hd S _ _ _ _
    (change_inner w hw σ ℓ hℓ S hs i j k h hi hj hk)
    (change_inner w hw σ ℓ hℓ S hs i' j' k' h' hi' hj' hk')]
  simp_rw [change_decomp σ ℓ S hs i j k h hi hj hk,change_decomp σ ℓ S hs i' j' k' h' hi' hj' hk',
    add_sub_cancel_left, both_scale w d, tie_covariance w hw d σ ℓ hℓ]
  conv_rhs =>
    rhs
    unfold both
    rw [← joint_scale]
  exact congrArg (_ + ·) (congrArg (jointMean w d)
    (funext fun _ => funext fun _ => mul_comm _ _))

include hw hs hℓ in
/-- `lem:changes` Root increment bound under joint exposure. -/
theorem change_bound (d : ℝ) (hn : ∀ i a, 0 ≤ w i a) (hd : 0 ≤ d)
    (i j k i' j' k' : I) (h : distinct i j k) (h' : distinct i' j' k')
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hi' : i' ∈ S) (hj' : j' ∈ S) (hk' : k' ∈ S)
    (huni : ∀ l ∈ S, ∀ a, w l a = uniformCell A) :
    both w d (change σ i j k ℓ) (change σ i' j' k' ℓ) ≤
      Real.exp (-d)^2 * uniformCell A * overlap (triangle i j k) (triangle i' j' k') +
      Real.exp (-d) * (uniformCell A)^2 := by
  rw [change_product w hw σ ℓ hℓ S hs d hn hd i j k i' j' k' h h' hi hj hk hi' hj' hk']
  apply add_le_add
  · apply increment_bound w hw _ _ _ _ _
      (triangle_legal w i j k h (huni i hi) (huni j hj) (huni k hk))
      (triangle_legal w i' j' k' h' (huni i' hi') (huni j' hj') (huni k' hk'))
    all_goals intros; unfold weights; split <;> norm_num
  · have hcol : both w d (collision i j k) (collision i' j' k') ≤ (uniformCell A)^2 := by
      refine le_trans (b := jointMean w d (fun x _ => collision i j k x)) ?_ ?_
      · refine joint_mono w d hn hd _ _ (fun x y => ?_)
        apply mul_le_of_le_one_right
        · unfold collision together
          split <;> split <;> norm_num
        · unfold collision together
          split <;> split <;> norm_num
      · rw [joint_first w d hw]
        exact (triple_mean w hw i j k h.1 h.2.1 h.2.2 (huni i hi) (huni j hj)).le
    exact le_trans (mul_le_mul_of_nonneg_left hcol (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.exp_pos _).le
        (by norm_num)) (sq_nonneg _))

end SweepTracts
