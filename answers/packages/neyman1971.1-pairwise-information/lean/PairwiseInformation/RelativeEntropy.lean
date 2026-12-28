import PairwiseInformation.Conditional

noncomputable section

namespace PairwiseInformation
open scoped BigOperators

theorem tiltWeight_pos (p : Weights) (anchor x : Counts) :
    0 < tiltWeight p anchor x := by
  exact mul_pos (multinomialCoefficient_pos x) (Real.exp_pos _)

theorem tiltNormalizer_pos (p : Weights) (s : Summary) (anchor : Counts)
    (ha : summary anchor = s) :
    0 < ∑ x ∈ fibre s, tiltWeight p anchor x := by
  apply Finset.sum_pos'
  · intro x _
    exact (tiltWeight_pos p anchor x).le
  · exact ⟨anchor, (mem_fibre anchor s).mpr ha, tiltWeight_pos p anchor anchor⟩

theorem conditional_sum_one {p : Weights} (hp : Positive p) (s : Summary)
    (anchor : Counts) (ha : summary anchor = s) :
    (∑ x ∈ fibre s, conditional p s x) = 1 := by
  calc
    _ = ∑ x ∈ fibre s,
        tiltWeight p anchor x / ∑ y ∈ fibre s, tiltWeight p anchor y := by
      apply Finset.sum_congr rfl
      intro x hx
      exact conditional_tilt hp s anchor x ha ((mem_fibre x s).mp hx)
    _ = 1 := by
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      exact mul_inv_cancel₀ (tiltNormalizer_pos p s anchor ha).ne'

/-- Exact log-density ratio inside one observed fibre. -/
theorem conditional_log_ratio {p q : Weights} (hp : Positive p) (hq : Positive q)
    (s : Summary) (anchor x : Counts) (ha : summary anchor = s)
    (hx : summary x = s) :
    Real.log (conditional p s x / conditional q s x) =
      ((x.a : ℝ) - anchor.a) * (contrast p - contrast q) +
        Real.log (∑ y ∈ fibre s, tiltWeight q anchor y) -
        Real.log (∑ y ∈ fibre s, tiltWeight p anchor y) := by
  rw [conditional_tilt hp s anchor x ha hx, conditional_tilt hq s anchor x ha hx]
  have hpZ := (tiltNormalizer_pos p s anchor ha).ne'
  have hqZ := (tiltNormalizer_pos q s anchor ha).ne'
  have hpw := (tiltWeight_pos p anchor x).ne'
  have hqw := (tiltWeight_pos q anchor x).ne'
  rw [Real.log_div (div_ne_zero hpw hpZ) (div_ne_zero hqw hqZ),
    Real.log_div hpw hpZ, Real.log_div hqw hqZ]
  simp only [tiltWeight, Real.log_mul (multinomialCoefficient_pos x).ne'
    (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- The full conditional KL divergence is a one-dimensional exponential-family expression.
The sums use the actual multinomial conditional law, not a surrogate experiment. -/
theorem conditional_kl {p q : Weights} (hp : Positive p) (hq : Positive q)
    (s : Summary) (anchor : Counts) (ha : summary anchor = s) :
    (∑ x ∈ fibre s, conditional p s x *
      Real.log (conditional p s x / conditional q s x)) =
      (contrast p - contrast q) *
        (∑ x ∈ fibre s, conditional p s x * ((x.a : ℝ) - anchor.a)) +
      Real.log (∑ x ∈ fibre s, tiltWeight q anchor x) -
      Real.log (∑ x ∈ fibre s, tiltWeight p anchor x) := by
  calc
    _ = ∑ x ∈ fibre s,
        ((contrast p - contrast q) *
          (conditional p s x * ((x.a : ℝ) - anchor.a)) +
        conditional p s x * Real.log (∑ y ∈ fibre s, tiltWeight q anchor y) -
        conditional p s x * Real.log (∑ y ∈ fibre s, tiltWeight p anchor y)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [conditional_log_ratio hp hq s anchor x ha ((mem_fibre x s).mp hx)]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, ← Finset.sum_mul, conditional_sum_one hp s anchor ha]
      ring

/-- Exact relative-entropy decomposition under pairwise compression, for any finite
positive weighted experiment. With normalized multinomial masses, the two terms
are the compressed KL divergence and the expected conditional KL divergence. -/
theorem kl_chain_rule (Ω : Finset Counts) (w v : Counts → ℝ)
    (hw : ∀ x ∈ Ω, 0 < w x) (hv : ∀ x ∈ Ω, 0 < v x) :
    (∑ x ∈ Ω, w x * Real.log (w x / v x)) =
      ∑ s ∈ Ω.image summary,
        let F := Ω.filter (fun x => summary x = s)
        let W := ∑ x ∈ F, w x
        let V := ∑ x ∈ F, v x
        W * Real.log (W / V) +
          ∑ x ∈ F, w x * Real.log ((w x / W) / (v x / V)) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Ω) (t := Ω.image summary)
    (g := summary) (fun x hx => Finset.mem_image_of_mem summary hx)
    (fun x => w x * Real.log (w x / v x))]
  apply Finset.sum_congr rfl
  intro s hs
  let F := Ω.filter (fun x => summary x = s)
  let W := ∑ x ∈ F, w x
  let V := ∑ x ∈ F, v x
  obtain ⟨r, hr, hrs⟩ := Finset.mem_image.mp hs
  have hrF : r ∈ F := Finset.mem_filter.mpr ⟨hr, hrs⟩
  have hW : 0 < W := by
    apply Finset.sum_pos'
    · intro x hx
      exact (hw x (Finset.mem_filter.mp hx).1).le
    · exact ⟨r, hrF, hw r hr⟩
  have hV : 0 < V := by
    apply Finset.sum_pos'
    · intro x hx
      exact (hv x (Finset.mem_filter.mp hx).1).le
    · exact ⟨r, hrF, hv r hr⟩
  change (∑ x ∈ F, w x * Real.log (w x / v x)) =
    W * Real.log (W / V) + ∑ x ∈ F, w x * Real.log ((w x / W) / (v x / V))
  calc
    _ = ∑ x ∈ F, (w x * Real.log (W / V) +
          w x * Real.log ((w x / W) / (v x / V))) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hwx := (hw x (Finset.mem_filter.mp hx).1).ne'
      have hvx := (hv x (Finset.mem_filter.mp hx).1).ne'
      rw [Real.log_div hwx hvx, Real.log_div hW.ne' hV.ne',
        Real.log_div (div_ne_zero hwx hW.ne') (div_ne_zero hvx hV.ne'),
        Real.log_div hwx hW.ne', Real.log_div hvx hV.ne']
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]

end PairwiseInformation
