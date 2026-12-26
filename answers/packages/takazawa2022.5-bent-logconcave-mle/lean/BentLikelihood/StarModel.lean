import BentLikelihood.Profiles

noncomputable section
open Set
namespace BentLikelihood

theorem star_exact_union {ι : Type*} [Nonempty ι] [DecidableEq ι]
    {κ : ℝ} {R : ι → ℝ} {u : ι → ℝ → ℝ} (hκ : 1 ≤ κ) :
    StarBent κ R u ↔ ∃ r, StarScaled κ r R u := by
  simp only [StarBent, StarScaled, bent_iff_union_scaled hκ]
  constructor
  · rintro ⟨hs, r, hr⟩
    exact ⟨r, hs, hr⟩
  · rintro ⟨r, hs, hr⟩
    exact ⟨hs, r, hr⟩

theorem star_scaled_convex {ι : Type*} [DecidableEq ι]
    {κ : ℝ} {r : ι} {R : ι → ℝ} :
    Convex ℝ {u : ι → ℝ → ℝ | StarScaled κ r R u} := by
  intro u hu v hv a b ha hb hab
  change StarScaled κ r R (fun i t => a * u i t + b * v i t)
  rcases hu with ⟨⟨huconc, huorigin⟩, huineq⟩
  rcases hv with ⟨⟨hvconc, hvorigin⟩, hvineq⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy c d hc hd hcd
    have h₁ := huconc i |>.2 hx hy hc hd hcd
    have h₂ := hvconc i |>.2 hx hy hc hd hcd
    simp only [smul_eq_mul] at h₁ h₂ ⊢
    have hm₁ := mul_le_mul_of_nonneg_left h₁ ha
    have hm₂ := mul_le_mul_of_nonneg_left h₂ hb
    nlinarith
  · intro i j
    simp only [huorigin i j, hvorigin i j]
  · intro i j hij x hx y hy
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨t, ht, rfl⟩ := hy
    have h₁ := huineq i j hij ((u i s - u i 0) / s) ⟨s, hs, rfl⟩
      ((u j t - u j 0) / t) ⟨t, ht, rfl⟩
    have h₂ := hvineq i j hij ((v i s - v i 0) / s) ⟨s, hs, rfl⟩
      ((v j t - v j 0) / t) ⟨t, ht, rfl⟩
    have hm₁ := mul_le_mul_of_nonneg_left h₁ ha
    have hm₂ := mul_le_mul_of_nonneg_left h₂ hb
    split_ifs at * <;> dsimp at * <;>
      simp only [sub_div, add_div, mul_div_assoc] at * <;> nlinarith

theorem optimal_over_star_union {ι : Type*} [Nonempty ι] [DecidableEq ι]
    {κ : ℝ} {R : ι → ℝ} (hκ : 1 ≤ κ)
    (score : (ι → ℝ → ℝ) → ℝ) (fits : ι → (ι → ℝ → ℝ))
    (hfits : ∀ r, StarScaled κ r R (fits r))
    (hopt : ∀ r u, StarScaled κ r R u → score u ≤ score (fits r))
    (rbest : ι) (hbest : ∀ r, score (fits r) ≤ score (fits rbest)) :
    StarBent κ R (fits rbest) ∧
      ∀ u, StarBent κ R u → score u ≤ score (fits rbest) := by
  refine ⟨(star_exact_union hκ).mpr ⟨rbest, hfits rbest⟩, ?_⟩
  intro u hu
  obtain ⟨r, hr⟩ := (star_exact_union hκ).mp hu
  exact (hopt r u hr).trans (hbest r)

/- This is the numerical gluing step behind the ordinary star-concavity
interpretation. R,S are distances to the spine in the stretched metric.
On the first piece, θ = lam(R+S)/R and a concave ray profile bounds its value
below by (1−θ)x+θc. The endpoint-to-spine inequality yields the full Jensen
inequality. The second piece follows by swapping endpoints. -/
theorem glue_first_piece {R S lam x y c z : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hlam : 0 ≤ lam) (hc : (S * x + R * y) / (R + S) ≤ c)
    (hz : (1 - lam * (R + S) / R) * x + (lam * (R + S) / R) * c ≤ z) :
    (1 - lam) * x + lam * y ≤ z := by
  have hRS : 0 < R + S := by linarith
  have hc' := (div_le_iff₀ hRS).mp hc
  have hmult := mul_le_mul_of_nonneg_left hc' hlam
  apply (mul_le_mul_iff_right₀ hR).mp
  have hz' := (mul_le_mul_iff_right₀ hR).mpr hz
  have heq : R * ((1 - lam * (R + S) / R) * x + (lam * (R + S) / R) * c) =
      R * x - lam * (R + S) * x + lam * (R + S) * c := by
    field_simp [ne_of_gt hR] <;> ring
  rw [heq] at hz'
  nlinarith


/- Literal realization of the secant counterexample by affine profiles on
unit arms; no feasibility predicate is replaced by an arbitrary set. -/
theorem affine_star_iff {ι : Type*} (κ c : ℝ) (a : ι → ℝ) :
    StarBent κ (fun _ : ι => 1) (fun i t => c + a i * t) ↔
      ∀ i j, i ≠ j → BendPair κ (a i) (a j) := by
  constructor
  · intro h i j hij
    exact h.2 i j hij (a i) ⟨1, ⟨by norm_num, le_rfl⟩, by simp⟩
      (a j) ⟨1, ⟨by norm_num, le_rfl⟩, by simp⟩
  · intro h
    refine ⟨⟨fun i => affine_concave c (a i), ?_⟩, ?_⟩
    · intro i j
      simp
    · intro i j hij x hx y hy
      obtain ⟨s, hs, hxs⟩ := hx
      obtain ⟨t, ht, hyt⟩ := hy
      have hx' : x = a i := by simpa [ne_of_gt hs.1] using hxs
      have hy' : y = a j := by simpa [ne_of_gt ht.1] using hyt
      simpa [hx', hy'] using h i j hij

theorem affine_star_nonconvex {κ : ℝ} (hκ : 1 < κ) :
    StarBent κ (fun _ : Fin 2 => 1)
      (fun i t => (if i = 0 then κ else -1) * t) ∧
    StarBent κ (fun _ : Fin 2 => 1)
      (fun i t => (if i = 0 then -1 else κ) * t) ∧
    ¬ StarBent κ (fun _ : Fin 2 => 1)
      (fun _ t => ((κ - 1) / 2) * t) := by
  have hpair := pair_midpoint_counterexample hκ
  have hiff : ∀ a : Fin 2 → ℝ,
      StarBent κ (fun _ : Fin 2 => 1) (fun i t => a i * t) ↔
        ∀ i j, i ≠ j → BendPair κ (a i) (a j) := by
    intro a
    simpa using affine_star_iff κ 0 a
  refine ⟨(hiff _).mpr ?_, (hiff _).mpr ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro h
    exact hpair.2.2 ((hiff _).mp h 0 1 (by decide))

end BentLikelihood
