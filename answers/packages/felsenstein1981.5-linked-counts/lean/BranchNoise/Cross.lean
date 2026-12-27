module
public import BranchNoise.Shape
@[expose] public noncomputable section
namespace BranchNoise
open Finset Filter Topology Real
open scoped Classical

theorem positive (f : ℝ → ℝ) (hf : Shape f) (h0 : 0 < f 0)
    (c : ContinuousOn f (Set.Ici 0)) (x : ℝ) (hx : 0 ≤ x) : 0 < f x := by
  by_contra! bad
  have zero (n : ℕ) : f (x*(1/2)^n) = 0 := by
    induction n with
    | zero =>
      simpa using le_antisymm bad (hf.1 0 0 x le_rfl hx)
    | succ n ih =>
      let y := x*(1/2)^n
      have hy : 0 ≤ y := by unfold y; positivity
      rw [pow_succ, ← mul_assoc, mul_one_div]
      change f (y/2) = 0
      by_contra a
      have t := hf.2 0 y (f 0 / f (y/2)) le_rfl hy
      change f y = 0 at ih
      rw [zero_add, ih, mul_zero, add_zero, mul_assoc, div_mul_cancel₀ _ a] at t
      linarith
  have l : Tendsto (fun n : ℕ => x*(1/2)^n) atTop (𝓝[Set.Ici 0] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul x
    · exact Eventually.of_forall fun n => show 0 ≤ x*(1/2)^n by positivity
  have r := (c 0 Set.self_mem_Ici).tendsto.comp l
  have e : f 0 = 0 := tendsto_nhds_unique r (by simpa only [Function.comp_def, zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)))
  linarith

theorem strict (f : ℝ → ℝ) (hf : Shape f) (h0 : 0 < f 0)
    (c : ContinuousOn f (Set.Ici 0)) (endpt : Tendsto f atTop (𝓝 0)) :
    StrictAntiOn f (Set.Ici 0) := by
  intro x hx y _ lt
  change 0 ≤ x at hx
  by_contra! flat
  let h := y-x
  have hh : 0 < h := by unfold h; linarith
  have step (n : ℕ) : f x ≤ f (x+n*h) ∧ f x ≤ f (x+n*h+h) := by
    induction n with
    | zero => simp [h, flat]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      refine ⟨ih.2, ?_⟩
      have t := hf.2 (x+n*h) (x+n*h+h+h) 1 (by positivity) (by positivity)
      rw [show (x+n*h+(x+n*h+h+h))/2 = x+n*h+h by ring] at t
      have a := decrease f hf x (x+n*h) hx (by simp [mul_nonneg, hh.le])
      linarith [ih.2]
  obtain ⟨b,hb⟩ := eventually_atTop.1 (endpt.eventually (gt_mem_nhds (positive f hf h0 c x hx)))
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-x)/h)
  have t := (div_lt_iff₀ hh).mp hn
  exact (hb (x+n*h) (by linarith)).not_ge (step n).1

theorem crossover (f : ℝ → ℝ) (hf : Shape f) (h0 : 0 < f 0)
    (c : ContinuousOn f (Set.Ici 0)) (endpt : Tendsto f atTop (𝓝 0))
    (θ : ℝ) (lo : 0 < θ) (hi : θ < 1) :
    ∃! x : ℝ, 0 < x ∧ f x = θ*f 0 := by
  have sm : θ*f 0 < f 0 := by nlinarith
  obtain ⟨b,hb,lt⟩ := ((eventually_ge_atTop 0).and
    (endpt.eventually (gt_mem_nhds (mul_pos lo h0)))).exists
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc' hb
    (c.mono Set.Icc_subset_Ici_self) (show θ*f 0 ∈ Set.Icc (f b) (f 0) from ⟨lt.le,sm.le⟩)
  have xp : 0 < x := hx.1.lt_of_ne (by intro z; rw [← z] at e; exact sm.ne e.symm)
  refine ⟨x, ⟨xp,e⟩, ?_⟩
  intro y hy
  exact (strict f hf h0 c endpt).injOn hy.1.le hx.1 (hy.2.trans e.symm)

theorem degenerate (f : ℝ → ℝ) (hf : Shape f) (h : f 0 = 0)
    (x : ℝ) (hx : 0 ≤ x) : f x = 0 := by
  exact le_antisymm ((decrease f hf 0 x le_rfl hx).trans h.le) (hf.1 0 0 x le_rfl hx)

end BranchNoise
