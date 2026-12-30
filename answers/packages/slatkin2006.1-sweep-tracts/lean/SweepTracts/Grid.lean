module

public import SweepTracts.Hold
public import SweepTracts.Spectral

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

open Filter Topology

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
variable (w : I → A → ℝ) (hw : ∀ i c, 0 ≤ w i c) (hw' : ∀ i, ∑ c, w i c = 1)
variable (C : (I → A) → Bool) (u : (I → A) → ℝ)
variable (hu : killed (jump w) C 0 (fun x => score C x) u)

include hw' in
/-- `thm:swept` Infinitesimal generator of the independent row process. -/
theorem reset_derivative (x : I → A) :
    HasDerivAt (fun d => future w u d x) (-lap (jump w) u x) 0 := by
  have h (J : Finset I) : HasDerivAt
      (fun d : ℝ => Real.exp (-(J.card:ℝ)*d) * level w u J x)
      (-(J.card:ℝ) * level w u J x) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (-(J.card:ℝ))).exp.mul_const (level w u J x))
  have he : lap (jump w) u x = ∑ J : Finset I, (J.card:ℝ) * level w u J x := by
    have hs := lap_sum (jump w) (level w u) (fun _ => 1) x
    simpa [level_sum, level_eigenvalue w hw'] using hs
  simp_rw [reset_expansion, he, ← Finset.sum_neg_distrib, ← neg_mul]
  exact HasDerivAt.fun_sum fun J _ => h J

include hw hu in
theorem reach_nonnegative (x : I → A) : 0 ≤ u x := by
  obtain ⟨y, _, hy⟩ := Finset.exists_min_image Finset.univ u ⟨x, Finset.mem_univ x⟩
  refine le_trans ?_ (hy x (Finset.mem_univ x))
  have h := hu y
  cases hc : C y
  · simp [hc, score] at h
    exact h.ge
  · simp [hc, score] at h
    have hle : lap (jump w) u y ≤ 0 := Finset.sum_nonpos fun z hz =>
      mul_nonpos_of_nonneg_of_nonpos ((jump_reversible w hw).2.1 _ _) (sub_nonpos.mpr (hy z hz))
    linarith

include hw' hu in
private theorem reach_slope (c : ℝ) (hc : c < 1) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ x, C x = true →
      c * δ + future w u δ x ≤ u x := by
  rw [eventually_all]
  intro x
  by_cases hx : C x = true
  · have h := hu x
    simp [hx, score] at h
    have hd := (reset_derivative w hw' u x).tendsto_slope_zero
    simp only [zero_add, reset_zero, smul_eq_mul, h] at hd
    have he := hd.eventually (gt_mem_nhds (show -(1:ℝ) < -c by linarith))
    have hl : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] (0:ℝ) := nhdsWithin_mono _ (fun _ h => ne_of_gt h)
    filter_upwards [he.filter_mono hl, self_mem_nhdsWithin] with δ hδ hp
    intro _
    have ht : 0 < δ := hp
    have hh := (inv_mul_lt_iff₀ ht).mp hδ
    linarith
  · exact Eventually.of_forall fun _ h => (hx h).elim

include hw hw' in
private theorem grid_upper_one (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) (x : I → A) :
    grid w C δ n x ≤ 1 := by
  induction n generalizing x with
  | zero => rw [grid, score]; split <;> norm_num
  | succ n ih =>
    rw [grid]
    cases hx : C x
    · simp [score,hx]
    · simp only [score, hx, ↓reduceIte, one_mul]
      refine le_trans ?_ (reset_mass w hw' δ x).le
      exact Finset.sum_le_sum fun y _ => mul_le_of_le_one_right
        ((reset_reversible w hw δ hδ).2.1 _ _) (ih y)

include hw hw' hu in
/-- `thm:swept` Bound on grid survival in terms of killed reach. -/
theorem grid_upper (δ c : ℝ) (hδ : 0 ≤ δ) (hc : 0 ≤ c)
    (he : ∀ x, C x = true → c * δ + future w u δ x ≤ u x)
    (n : ℕ) (x : I → A) :
    c * (n*δ) * grid w C δ n x ≤ u x := by
  induction n generalizing x with
  | zero => simpa using reach_nonnegative w hw C u hu x
  | succ n ih =>
    cases hx : C x
    · simpa [grid,score,hx] using reach_nonnegative w hw C u hu x
    · have h₁ := mul_le_of_le_one_right (mul_nonneg hc hδ)
        (grid_upper_one w hw hw' C δ hδ (n+1) x)
      have h₂ : c * (n*δ) * grid w C δ (n+1) x ≤ future w u δ x := by
        simp only [grid,score,hx,↓reduceIte,one_mul,future,Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (ih y) ((reset_reversible w hw δ hδ).2.1 _ _)
      push_cast
      linarith only [h₁,h₂,he x hx]

include hw hw' hu in
/-- `thm:swept` Conditional one-sided reach lower bound at any test distance. -/
theorem sweep_reach (r t s : List (A → I)) (a b : A)
    (hs : separate r t s) (hc : conclusive C r t s a b)
    (x : I → A) (f : A) (hf : carriers x s Set.univ f) (d : ℝ) (hd : 0 < d) :
    d * Real.exp (-2 * s.length * d *
      (1 + (r.length + (t.length:ℝ))*d)) ≤ u x := by
  let p := Real.exp (-2 * s.length * d * (1 + (r.length + (t.length:ℝ))*d))
  have ht : Tendsto (fun c : ℝ => c * d * p) (𝓝[<] 1) (𝓝 (d*p)) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (show Tendsto (fun c : ℝ => c) (𝓝 1) (𝓝 1) from tendsto_id)
      (s := Set.Iio 1)).mul_const d |>.mul_const p
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0:ℝ)<1 by norm_num))] with c hc' hc₀
  have hc₀' : 0 ≤ c := (show (0:ℝ) < c from hc₀).le
  have ht' : Tendsto (fun n : ℕ => d / n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_pos hd (by exact_mod_cast hn)
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop 0).and
    (ht'.eventually (reach_slope w hw' C u hu c hc'))).exists
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hδ := (div_pos hd hn').le
  have hnd : (n:ℝ) * (d/n) = d := by field_simp
  have hg := grid_survival w r t s a b _ C hw hw' hδ hs hc n x f hf
  have hb := grid_upper w hw hw' C u hu _ _ hδ hc₀' he n x
  rw [hnd] at hg hb
  exact le_trans (mul_le_mul_of_nonneg_left hg (mul_nonneg hc₀' hd.le)) hb

end SweepTracts
