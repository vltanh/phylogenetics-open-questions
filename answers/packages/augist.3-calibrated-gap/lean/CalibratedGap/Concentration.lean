module

public import CalibratedGap.PowerDefs
public import CalibratedGap.Product

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace CalibratedGap

variable {G : Type} [Fintype G]

lemma tiltDeriv (p X : G → ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (tiltMoment p X n) (tiltMoment p X (n+1) s) s := by
  apply HasDerivAt.fun_sum
  intro i _
  convert (((hasDerivAt_id' s).mul_const (X i)).exp).const_mul (p i * (X i)^n) using 1
  rw [pow_succ]
  ring

lemma tiltPos (p X : G → ℝ) (hp : Law p) (s : ℝ) : 0 < tiltMoment p X 0 s := by
  simp only [tiltMoment,pow_zero,mul_one]
  obtain ⟨i,hi,h⟩ := exists_ne_zero_of_sum_ne_zero (hp.2.trans_ne one_ne_zero)
  exact sum_pos' (fun j _ => mul_nonneg (hp.1 j) (Real.exp_pos _).le)
    ⟨i,hi,mul_pos (lt_of_le_of_ne (hp.1 i) h.symm) (Real.exp_pos _)⟩

lemma secondBound (p X : G → ℝ) (hp : Law p) (hx : ∀ i, |X i| ≤ 1) (s : ℝ) :
    tiltMoment p X 2 s ≤ tiltMoment p X 0 s := by
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ (hp.1 _)
  rw [pow_zero, ← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (hx i)

lemma meanBound (p X : G → ℝ) (hp : Law p) (hx : ∀ i, |X i| ≤ 1)
    (s : ℝ) (hs : 0 ≤ s) :
    tiltMoment p X 1 s / tiltMoment p X 0 s ≤ average p X + s := by
  let f := tiltMoment p X 0
  let g := tiltMoment p X 1
  let h := tiltMoment p X 2
  let F (t : ℝ) := g t / f t - t
  let dF (t : ℝ) := (h t * f t - g t * g t) / (f t)^2 - 1
  have hd (t : ℝ) : HasDerivAt F (dF t) t :=
    ((tiltDeriv p X 1 t).fun_div (tiltDeriv p X 0 t)
      (tiltPos _ _ hp t).ne').fun_sub (hasDerivAt_id' t)
  have ha : Antitone F := by
    apply antitone_of_hasDerivAt_nonpos hd
    intro t
    have hf : 0 < f t := tiltPos _ _ hp t
    change (h t * f t - g t * g t) / (f t)^2 - 1 ≤ 0
    rw [sub_nonpos, div_le_one (by positivity : 0 < f t ^ 2),sq]
    apply le_trans (sub_le_self _ (mul_self_nonneg _))
    exact mul_le_mul_of_nonneg_right (secondBound _ _ hp hx _) hf.le
  have he : tiltMoment p X 0 0 = 1 := by simp [tiltMoment,hp.2]
  have hg : tiltMoment p X 1 0 = average p X := by simp [tiltMoment,average]
  have := ha hs
  simp only [F,f,g,he,hg,div_one,sub_zero] at this
  exact sub_le_iff_le_add.mp this

/-- `lem:bounded` The log moment generating function of a variable in the unit symmetric interval has curvature at most one. -/
theorem finiteMgf (p X : G → ℝ) (hp : Law p) (hx : ∀ i, |X i| ≤ 1)
    (s : ℝ) (hs : 0 ≤ s) :
    (∑ i, p i * Real.exp (s * X i)) ≤ Real.exp (s * average p X + s^2/2) := by
  let f := tiltMoment p X 0
  let g := tiltMoment p X 1
  let m := average p X
  let F (t : ℝ) := Real.log (f t) - (t * m + t^2/2)
  let dF (t : ℝ) := g t / f t - (m+t)
  have hd (t : ℝ) : HasDerivAt F (dF t) t := by
    convert ((tiltDeriv p X 0 t).log (tiltPos _ _ hp t).ne').fun_sub
      (((hasDerivAt_id' t).mul_const m).fun_add (((hasDerivAt_id' t).pow 2).div_const 2)) using 1
    simp [dF,f,g]
  have ha : AntitoneOn F (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt)
    intro t ht
    exact sub_nonpos.mpr (meanBound _ _ hp hx t (interior_subset ht))
  have he : f 0 = 1 := by simp [f,tiltMoment,hp.2]
  have hl := ha (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  have hz : F 0 = 0 := by simp [F,he]
  rw [hz] at hl
  have hh := (Real.log_le_iff_le_exp (tiltPos _ _ hp s)).mp (sub_nonpos.mp hl)
  simpa only [tiltMoment,pow_zero,mul_one] using hh

/-- `thm:bounded` Independent finite variables in the unit symmetric interval have an exponential upper tail. -/
theorem finiteHoeffding {L : ℕ} (p X : Fin L → G → ℝ) (hp : ∀ i, Law (p i))
    (hx : ∀ i j, |X i j| ≤ 1) (a : ℝ) (ha : 0 ≤ a) :
    tail (joint p) (aggregate X) ((∑ i, average (p i) (X i)) + L * a) ≤
      Real.exp (-(L:ℝ) * a^2 / 2) := by
  let b := (∑ i, average (p i) (X i)) + L * a
  apply le_of_mul_le_mul_right _ (Real.exp_pos (a*b))
  calc
    _ ≤ ∑ w, joint p w * Real.exp (a * aggregate X w) := by
      unfold tail
      rw [sum_mul]
      apply sum_le_sum
      intro w _
      have h := (jointLaw p hp).1 w
      split
      next hw => exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hw ha)) h
      next => exact (zero_mul _).le.trans (mul_nonneg h (Real.exp_pos _).le)
    _ = ∏ i, ∑ j, p i j * Real.exp (a * X i j) := by
      simp only [aggregate,joint,mul_sum,Real.exp_sum,Fintype.prod_sum,prod_mul_distrib]
    _ ≤ ∏ i, Real.exp (a * average (p i) (X i) + a^2/2) := by
      exact prod_le_prod₀
        (fun i _ => sum_nonneg fun j _ => mul_nonneg ((hp i).1 j) (Real.exp_pos _).le)
        (fun i _ => finiteMgf _ _ (hp i) (hx i) _ ha)
    _ = _ := by
      rw [← Real.exp_sum,← Real.exp_add,sum_add_distrib, ← mul_sum, sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      unfold b
      congr 1
      ring

end CalibratedGap
