module

public import OrientedBlocks.Cross

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {f g : Mass} {a b c d s l z w : ℝ}

theorem open_product (hz : z ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    z*w ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨mul_pos hz.1 hw.1,(mul_lt_of_lt_one_right hz.1 hw.2).trans hz.2⟩

private theorem shift_den (s a c X Y : ℝ) (he : c = s*(1+a)-1) (hu : U s X*Y = X) :
    U s X*(1+c*Y) = s*(1+a*X) := by
  have h : U s X + c*X = s*(1+a*X) := by rw [he,U]; ring
  linear_combination c*hu + h

theorem cross_relation (hf : positiveLength f) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : crossEqual f g a b c d)
    (hc' : c = s*(1+a)-1) (hd' : d = s*(1+b)-1) (hu : shifted f g s) :
    relation f s (a*b*s^2/(c*d)) := by
  intro z hz w hw
  let X := pgf f z
  let Y := pgf f w
  let T := pgf f (z*w)
  let k := a*b*s^2/(c*d)
  have hx : 0 ≤ X := (pgf_range hf.1 (Set.Ioo_subset_Icc_self hz)).1
  have hy : 0 ≤ Y := (pgf_range hf.1 (Set.Ioo_subset_Icc_self hw)).1
  have mul : a*b*covar f z w*s^2 = c*d*covar g z w * U s X * U s Y := by
    apply mul_right_cancel₀ (show (1+a*X)*(1+b*Y) ≠ 0 by positivity)
    calc
      _ = a*b*covar f z w * (s*(1+a*X)) * (s*(1+b*Y)) := by ring
      _ = _ := by
        rw [← shift_den s a c X _ hc' (hu z hz),← shift_den s b d Y _ hd' (hu w hw)]
        have e : a*b*covar f z w*((1+c*pgf g z)*(1+d*pgf g w)) =
            c*d*covar g z w*((1+a*X)*(1+b*Y)) := he z hz w hw
        linear_combination U s X * U s Y * e
  have mk : k * covar f z w = covar g z w * U s X * U s Y := by
    unfold k
    rw [div_mul_eq_mul_div,div_eq_iff (mul_pos hc hd).ne']
    linear_combination mul
  have hT : U s T * pgf g (z*w) = T := hu _ (open_product hz hw)
  have hX : U s X * pgf g z = X := hu z hz
  have hY : U s Y * pgf g w = Y := hu w hw
  change k * covar f z w * U s T = T * U s X * U s Y - X * Y * U s T
  rw [mk,covar]
  calc
    _ = (U s T * pgf g (z*w)) * U s X * U s Y -
        (U s X * pgf g z) * (U s Y * pgf g w) * U s T := by ring
    _ = _ := by rw [hT,hX,hY]

theorem limit_shape (hf : positiveLength f) {m : ℕ} (hm : minSupport f m)
    (hr : relation f s l) (hs : 0 < s) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    (l-1)*(z^m - pgf f z) = (s-1)*z^m*(1-pgf f z) := by
  let X := pgf f z
  let Y := pgf f
  let T (w : ℝ) := pgf f (z*w)
  have hm0 := pgf_right_zero hf
  have hmz : Tendsto T (𝓝[>] 0) (𝓝 0) := by
    have t : Tendsto (fun w : ℝ => z*w) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa using (tendsto_const_nhds (x := z)).mul
          (show Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact mul_pos hz.1 hw
    exact hm0.comp t
  have tT : Tendsto (fun w => T w / w^m) (𝓝[>] 0) (𝓝 (f m*z^m)) := scaled_limit hf.1 hm hz
  have tY := unscaled_limit hf.1 hm
  have tU {g : ℝ → ℝ} (ht : Tendsto g (𝓝[>] 0) (𝓝 0)) :
      Tendsto (fun w => U s (g w)) (𝓝[>] 0) (𝓝 s) := by
    simpa [U] using ((ht.const_mul (s-1)).const_sub s)
  have ht := tU hmz
  have hy := tU hm0
  have he : l * (f m * z^m - X*f m) * s = f m * z^m * U s X * s - X*f m*s := by
    apply tendsto_nhds_unique_of_eventuallyEq
      (((tT.sub (tY.const_mul X)).const_mul l).mul ht)
      ((((tT.mul_const (U s X)).mul hy)).sub ((tY.const_mul X).mul ht))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with w hw
    have eq := hr z hz w hw
    change l * (T w - X * Y w) * U s (T w) =
      T w * U s X * U s (Y w) - X * Y w * U s (T w) at eq
    change l * (T w / w^m - X * (Y w/w^m)) * U s (T w) =
      T w/w^m * U s X * U s (Y w) - X * (Y w/w^m) * U s (T w)
    linear_combination (1/w^m) * eq
  apply mul_left_cancel₀ (mul_pos hm.2.1 hs).ne'
  unfold U X at he
  linear_combination he

end OrientedBlocks
