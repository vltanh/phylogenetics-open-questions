import LilyLongBranch.Empirical

open scoped Topology

namespace LilyLongBranch

noncomputable section
open Filter

/-- Estimating β from the same alignment needs only convergence of the
frequencies and β and continuity of the positive candidate probabilities. -/
theorem estimated_score_tendsto {Θ : Type*} [TopologicalSpace Θ]
    {p : Word → ℝ} {pN : ℕ → Word → ℝ} {θ : Θ} {θN : ℕ → Θ}
    {q : Θ → Word → ℝ}
    (hp : ∀ x, Tendsto (fun n => pN n x) atTop (𝓝 (p x)))
    (hθ : Tendsto θN atTop (𝓝 θ))
    (hq : ∀ x, ContinuousAt (fun t => q t x) θ)
    (hpos : ∀ x, 0 < q θ x) :
    Tendsto (fun n => score (pN n) (q (θN n))) atTop (𝓝 (score p (q θ))) := by
  unfold score finiteMean
  apply tendsto_finsetSum
  intro x _
  apply (hp x).mul
  have ht : Tendsto (fun n => 256 * q (θN n) x) atTop (𝓝 (256 * q θ x)) :=
    tendsto_const_nhds.mul ((hq x).tendsto.comp hθ)
  exact ht.log (ne_of_gt (mul_pos (by norm_num) (hpos x)))

theorem posterior_mass_nonnegative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prior : ι → ℝ) (hp : ∀ i, 0 ≤ prior i) (s : ι → ℝ) (n : ℝ) (A : Finset ι) :
    0 ≤ posteriorMass prior s n A := by
  unfold posteriorMass rootWeight
  apply div_nonneg <;> apply Finset.sum_nonneg <;> intro i _ <;>
    exact mul_nonneg (hp i) (Real.exp_pos _).le

/-- Finite-sample grouped posterior bound. It concerns the sum over all bad
rootings, not just the largest individual root likelihood. -/
theorem posterior_gap_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prior : ι → ℝ) (hp : ∀ i, 0 < prior i) (s : ι → ℝ)
    (n δ : ℝ) (hn : 0 ≤ n) (A : Finset ι) (j : ι)
    (hgap : ∀ i ∈ A, s i + δ ≤ s j) :
    posteriorMass prior s n A ≤
      ((∑ i ∈ A, prior i) / prior j) * Real.exp (-n * δ) := by
  have hw : ∀ i, 0 < rootWeight prior s n i := by
    intro i; exact mul_pos (hp i) (Real.exp_pos _)
  have hden : rootWeight prior s n j ≤ ∑ i, rootWeight prior s n i :=
    Finset.single_le_sum (fun i _ => (hw i).le) (Finset.mem_univ j)
  have hdenpos : 0 < ∑ i, rootWeight prior s n i := lt_of_lt_of_le (hw j) hden
  have he : Real.exp (n * (s j - δ)) = Real.exp (n * s j) * Real.exp (-n * δ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hnum : (∑ i ∈ A, rootWeight prior s n i) ≤
      (∑ i ∈ A, prior i) * (Real.exp (n * s j) * Real.exp (-n * δ)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    unfold rootWeight
    apply mul_le_mul_of_nonneg_left _ (hp i).le
    rw [← he]
    apply Real.exp_le_exp.mpr
    nlinarith [hgap i hi]
  have hprior : 0 ≤ ∑ i ∈ A, prior i := Finset.sum_nonneg (fun i _ => (hp i).le)
  have hB : 0 ≤ ((∑ i ∈ A, prior i) / prior j) * Real.exp (-n * δ) :=
    mul_nonneg (div_nonneg hprior (hp j).le) (Real.exp_pos _).le
  have hid : ((∑ i ∈ A, prior i) / prior j) * Real.exp (-n * δ) *
      rootWeight prior s n j =
      (∑ i ∈ A, prior i) * (Real.exp (n * s j) * Real.exp (-n * δ)) := by
    unfold rootWeight
    field_simp [ne_of_gt (hp j)]
    <;> ring
  unfold posteriorMass
  apply (div_le_iff₀ hdenpos).2
  calc
    _ ≤ _ := hnum
    _ = _ := hid.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hden hB

theorem eventual_score_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ι → ℝ} {sN : ℕ → ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ i, Tendsto (fun n => sN n i) atTop (𝓝 (s i)))
    (A : Finset ι) (j : ι) (hgap : ∀ i ∈ A, s i + δ ≤ s j) :
    ∀ᶠ n in atTop, ∀ i ∈ A, sN n i + δ / 2 ≤ sN n j := by
  apply (eventually_all_finset A).2
  intro i hi
  have ht := (hs j).sub (hs i)
  have hstrict : δ / 2 < s j - s i := by linarith [hgap i hi]
  have he := (tendsto_order.1 ht).1 (δ / 2) hstrict
  filter_upwards [he] with n hn
  linarith

/-- Conditional on empirical score convergence, a strict population gap makes
the entire posterior mass of the unwanted unrooted groups tend to zero. -/
theorem grouped_posterior_vanishes {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prior : ι → ℝ) (hp : ∀ i, 0 < prior i)
    {s : ι → ℝ} {sN : ℕ → ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ i, Tendsto (fun n => sN n i) atTop (𝓝 (s i)))
    (A : Finset ι) (j : ι) (hgap : ∀ i ∈ A, s i + δ ≤ s j) :
    Tendsto (fun n => posteriorMass prior (sN n) n A) atTop (𝓝 0) := by
  have he := eventual_score_gap hδ hs A j hgap
  have hbound : ∀ᶠ n : ℕ in atTop,
      posteriorMass prior (sN n) n A ≤
        ((∑ i ∈ A, prior i) / prior j) * Real.exp (-(n : ℝ) * (δ / 2)) := by
    filter_upwards [he] with n hn
    exact posterior_gap_bound prior hp (sN n) n (δ / 2) (by positivity) A j hn
  have hexp : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ) * (δ / 2))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun n : ℕ => (n : ℝ) * (δ / 2)) atTop atTop :=
      Filter.Tendsto.atTop_mul_const (by linarith) tendsto_natCast_atTop_atTop
    have heq :
        (fun n : ℕ => Real.exp (-(n : ℝ) * (δ / 2))) =
          (fun x : ℝ => Real.exp (-x)) ∘ (fun n : ℕ => (n : ℝ) * (δ / 2)) := by
      funext n
      rw [Function.comp_apply, neg_mul]
    rw [heq]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have hzero : Tendsto (fun n : ℕ => ((∑ i ∈ A, prior i) / prior j) *
      Real.exp (-(n : ℝ) * (δ / 2))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hexp
  apply squeeze_zero' _ hbound hzero
  exact Eventually.of_forall (fun n => posterior_mass_nonnegative prior (fun i => (hp i).le) (sN n) n A)

end
end LilyLongBranch
