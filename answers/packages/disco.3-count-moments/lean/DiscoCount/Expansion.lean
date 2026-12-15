module
public import DiscoCount.Rare

@[expose] public noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal

namespace DiscoCount
variable {Ω V L : Type*} [MeasurableSpace Ω]

theorem rare_ranges (clamp mean : Bool) (i j : ℕ) (hij : i < j) (hj : j < 4) :
    1/32 ≤ rareDen clamp false i j ∧ 0 ≤ rareDen clamp true i j ∧ rareDen clamp true i j ≤ 2 ∧
    |rareBase clamp mean i j| ≤ 2 ∧ |rareSlope clamp mean i j| ≤ 256 := by
  cases clamp <;> cases mean <;> interval_cases j <;> interval_cases i <;> decide +kernel


theorem rare_tail (f : ℝ) (hf : 0 ≤ f) (hu : f ≤ 1/10)
    (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j)
    (hb : ∀ j, z j ≤ 3*((j:ℝ)+3)^3 * f^(j+2)) :
    Summable z ∧ ∑' j, z j ≤ 108 * f^2 := by
  let b := fun j : ℕ => 3*((j:ℝ)+3)^3 * f^(j+2)
  have step : ∀ j, b (j+1) ≤ b j * (1/4) := by
    intro j
    have h1 : 3*((j:ℝ)+1+3)^3 * f ≤ 3*((j:ℝ)+3)^3 * (1/4) := by
      have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
      have he : 0 ≤ (j:ℝ)^3 := by positivity
      linarith only [he, hj, sq_nonneg (j:ℝ),
        mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 3*((j:ℝ)+1+3)^3)]
    unfold b
    rw [Nat.cast_add, Nat.cast_one, show j + 1 + 2 = (j+2)+1 by omega, pow_succ f]
    linarith only [mul_le_mul_of_nonneg_right h1 (pow_nonneg hf (j+2))]
  have bound : ∀ j, z j ≤ 81*f^2 * (1/4)^j := by
    intro j
    apply (hb j).trans
    change b j ≤ _
    induction j with
    | zero => norm_num [b]
    | succ j ih =>
      rw [pow_succ (1/4:ℝ), ← mul_assoc]
      exact (step j).trans (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 1/4))
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).mul_left (81*f^2)
  have hs := Summable.of_nonneg_of_le hz bound h.summable
  refine ⟨hs, (hs.tsum_le_tsum bound h.summable).trans ?_⟩
  rw [h.tsum_eq]
  exact le_of_eq (by ring)

theorem rare_ratio (f r s x y h N T : ℝ)
    (hf : 0 ≤ f) (hu : f ≤ 1/1000000000)
    (hr : 1/32 ≤ r) (hs : 0 ≤ s) (hs' : s ≤ 2)
    (hx : |x| ≤ 2) (hh : |h| ≤ 256) (he : y - s*x = r*h)
    (hn : |N - (r*x + f*y)| ≤ 400*f^2) (ht : |T - (r + f*s)| ≤ 400*f^2) :
    0 < T ∧ |N/T - (x + f*h)| ≤ 200000*f^2 := by
  have ht' : 1/64 ≤ T := by
    nlinarith [(abs_le.mp ht).1, mul_nonneg hf hs]
  have ht0 : 0 < T := by linarith
  have hxh : |x + f*h| ≤ 3 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg hf]
    nlinarith
  have heq : N - (x + f*h)*T =
      N - (r*x + f*y) - (x + f*h)*(T-(r+f*s)) - s*h*f^2 := by
    linear_combination f * he
  have h1 : |(x + f*h)*(T-(r+f*s))| ≤ 3*(400*f^2) := by
    rw [abs_mul]
    exact mul_le_mul hxh ht (abs_nonneg _) (by norm_num)
  have h2 : |s*h*f^2| ≤ 2*256*f^2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg (sq_nonneg f)]
    gcongr
  refine ⟨ht0, ?_⟩
  rw [div_sub' ht0.ne', abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
  rw [mul_comm T, heq]
  have he1 := mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 200000*f^2)
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_sub _ _) h2).trans ?_
  linarith [sq_nonneg f]

theorem rare_sign (f G H g h : ℝ) (hf : 0 < f) (hu : f ≤ 1/1000000000)
    (hg : 1/128 ≤ g) (hh : h ≤ -1/128)
    (hG : |G - f*g| ≤ 800000*f^2) (hH : |H - f*h| ≤ 800000*f^2) :
    H < 0 ∧ 0 < G := by
  constructor
  · nlinarith [(abs_le.mp hH).2, mul_le_mul_of_nonneg_left hh hf.le]
  · nlinarith [(abs_le.mp hG).1, mul_le_mul_of_nonneg_left hg hf.le]

theorem rare_failure (clamp mean : Bool) (f : ℝ) (D : ℕ → ℕ → ℝ)
    (hf : 0 < f) (hu : f ≤ 1/1000000000)
    (herr : ∀ i j, i < j → j < 4 →
      |D i j - ((rareBase clamp mean i j : ℝ) + f * rareSlope clamp mean i j)| ≤ 200000*f^2) :
    D 0 3 + D 1 2 < D 0 1 + D 2 3 ∧ D 0 1 + D 2 3 < D 0 2 + D 1 3 := by
  obtain ⟨hG,hH,hg,hh⟩ := rare_coefficients clamp mean
  have G : (rareG (rareBase clamp mean) : ℝ) = 0 := by exact_mod_cast hG
  have H : (rareH (rareBase clamp mean) : ℝ) = 0 := by exact_mod_cast hH
  have g : (1:ℝ)/128 ≤ (rareG (rareSlope clamp mean) : ℝ) := by
    rw [hg]
    cases clamp <;> cases mean <;> norm_num
  have h : (rareH (rareSlope clamp mean) : ℝ) ≤ -1/128 := by
    rw [hh]
    cases clamp <;> cases mean <;> norm_num
  obtain ⟨u,v⟩ := rare_sign f (D 0 2 + D 1 3 - D 0 1 - D 2 3)
      (D 0 3 + D 1 2 - D 0 1 - D 2 3) _ _ hf hu g h (by
    unfold rareG at G ⊢
    push_cast at G ⊢
    rw [abs_le]
    constructor <;> linarith only [G, abs_le.mp (herr 0 2 (by decide) (by decide)),
      abs_le.mp (herr 1 3 (by decide) (by decide)), abs_le.mp (herr 0 1 (by decide) (by decide)),
      abs_le.mp (herr 2 3 (by decide) (by decide))]) (by
    unfold rareH at H ⊢
    push_cast at H ⊢
    rw [abs_le]
    constructor <;> linarith only [H, abs_le.mp (herr 0 3 (by decide) (by decide)),
      abs_le.mp (herr 1 2 (by decide) (by decide)), abs_le.mp (herr 0 1 (by decide) (by decide)),
      abs_le.mp (herr 2 3 (by decide) (by decide))])
  constructor <;> linarith only [u,v]

theorem rare_estimator (clamp mean : Bool) (f : ℝ) (N T : ℕ → ℕ → ℝ)
    (hf : 0 < f) (hu : f ≤ 1/1000000000)
    (hn : ∀ i j, i < j → j < 4 →
      |N i j - ((rareNum clamp false mean i j : ℝ) + f * rareNum clamp true mean i j)| ≤ 400*f^2)
    (ht : ∀ i j, i < j → j < 4 →
      |T i j - ((rareDen clamp false i j : ℝ) + f * rareDen clamp true i j)| ≤ 400*f^2) :
    let D := fun i j => N i j / T i j
    D 0 3 + D 1 2 < D 0 1 + D 2 3 ∧ D 0 1 + D 2 3 < D 0 2 + D 1 3 := by
  apply rare_failure clamp mean f (fun i j => N i j / T i j) hf hu
  intro i j hij hj
  obtain ⟨hr,hs,hs',hx,hh⟩ := rare_ranges clamp mean i j hij hj
  have hden : (rareDen clamp false i j : ℝ) ≠ 0 := by
    exact_mod_cast (rare_den_pos clamp i j hij hj).ne'
  have he : (rareNum clamp true mean i j : ℝ) - rareDen clamp true i j * (rareBase clamp mean i j : ℝ) =
      rareDen clamp false i j * (rareSlope clamp mean i j : ℝ) := by
    unfold rareSlope
    push_cast
    field_simp
  have he' : (rareDen clamp false i j : ℝ) * rareBase clamp mean i j = rareNum clamp false mean i j := by
    unfold rareBase
    push_cast
    field_simp
  exact (rare_ratio f _ _ _ _ _ _ _ hf.le hu (by
    have hc : (((1:ℚ)/32 : ℚ) : ℝ) ≤ (rareDen clamp false i j : ℝ) := by exact_mod_cast hr
    push_cast at hc
    exact hc)
    (by exact_mod_cast hs) (by exact_mod_cast hs') (by exact_mod_cast hx)
    (by exact_mod_cast hh) he (by rw [he']; exact hn i j hij hj) (ht i j hij hj)).2

end DiscoCount
