module
public import Polymorphism.Bounds
public section

open Filter

namespace Polymorphism

/-- The killed laws converge and the limiting similarity has the paper's strict clock gap. -/
theorem clock_similarity_gap (rates : Rates) (kind : Similarity) (height : ℝ)
    (_hheight : 0 < height) :
    ∃ s : ℝ → ℝ,
      (∀ u, 0 ≤ u → u ≤ height →
        Tendsto (fun budget => truncatedScore rates kind budget height u)
          atTop (nhds (s u))) ∧
      (∀ u v, 0 ≤ u → u < v → v ≤ height → clockGap rates kind height u v ≤ s v - s u) := by
  refine ⟨population rates kind height, fun _ hu uh => segmentLimit rates kind hu uh, ?_⟩
  intro u v hu uv vh
  exact (uniformGap rates kind hu uv.le).trans (depth_gap rates kind hu uv.le vh)

/-- A lower bound with explicit dependence on the split depths. -/
theorem depth_similarity_gap (r : Rates) (kind : Similarity) (h : ℝ) :
    ∃ s : ℝ → ℝ,
      (∀ u, 0 ≤ u → u ≤ h →
        Tendsto (fun b => truncatedScore r kind b h u) atTop (nhds (s u))) ∧
      (∀ u v, 0 ≤ u → u ≤ v → v ≤ h →
        (if kind = .jaccard then 2/3 else witnessFactor kind) * r.birth * (v-u) *
          Real.exp (-r.birth*u - (r.birth + r.death 2)*(2*h-v-u)) ≤ s v - s u) := by
  refine ⟨population r kind h, fun _ hu uh => segmentLimit r kind hu uh, ?_⟩
  intro u v hu uv vh
  have g := depth_gap r kind hu uv vh
  cases kind <;> exact g

/-- An entrywise error below half a true triple gap preserves the preferred pair. -/
theorem preserve_close_pairs {α : Type} (clean empirical : α → α → ℝ)
    (gap : ℝ) (herr : ∀ x y, x ≠ y → |empirical x y - clean x y| < gap / 2) :
    closePairsPreserved clean empirical gap := by
  intro x y z hxy hxz hyz h₁ h₂
  have e₁ := abs_lt.mp (herr x y hxy)
  have e₂ := abs_lt.mp (herr x z hxz)
  have e₃ := abs_lt.mp (herr y z hyz)
  constructor <;> linarith

/-- A clade merge is strictly preferable if every anchored comparison favors it. -/
theorem linkage_preference {α : Type} (s : α → α → ℝ) (A B C : Finset α)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (cmp : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, s a b < s a c) :
    (∑ a ∈ A, (∑ b ∈ B, s a b) / B.card) / A.card <
    (∑ a ∈ A, (∑ c ∈ C, s a c) / C.card) / A.card := by
  have pos := Finset.card_pos.mpr ha
  exact div_lt_div_of_pos_right (Finset.sum_lt_sum_of_nonempty ha
    fun a ea => averageStrict hb hc _ _ (cmp a ea)) (by positivity)

/-- Interval truncation adds at most the omitted mass to a continuation error. -/
theorem interval_error {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : Matrix ι ι ℝ) (r t : ℝ) (j : ℕ)
    (hq : stochasticGenerator q) (hr : 0 < r) (ht : 0 ≤ t)
    (hexit : ∀ i, -(q i i) ≤ r) (x : ι) (f g : ι → ℝ) (ε : ℝ)
    (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1) (hfg : ∀ y, g y ≤ f y ∧ f y - g y ≤ ε) :
    0 ≤ (∑ y, transition q r t x y * f y) - ∑ y, transitionPartial q r t j x y * g y ∧
      (∑ y, transition q r t x y * f y) - ∑ y, transitionPartial q r t j x y * g y ≤
        ε + omittedMass (r*t) j := by
  have e := payError (stochasticKernel hq hr ht) x hfg
  have z := truncation q j hq hr ht hexit x g hg
  unfold avg kernel at e z
  constructor <;> linarith

/-- Entrywise likelihood loss after truncating the Poisson expansion. -/
theorem uniformization_tail {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : Matrix ι ι ℝ) (r t : ℝ) (j : ℕ)
    (hq : stochasticGenerator q) (hr : 0 < r) (ht : 0 ≤ t)
    (hexit : ∀ i, -(q i i) ≤ r) (x y : ι) :
    0 ≤ transition q r t x y - transitionPartial q r t j x y ∧
      transition q r t x y - transitionPartial q r t j x y ≤ omittedMass (r * t) j := by
  let f := fun z => if z = y then (1:ℝ) else 0
  have b : ∀ z, f z ∈ Set.Icc (0:ℝ) 1 := by
    intro z
    unfold f
    split <;> simp
  simpa [avg,kernel,f] using truncation q j hq hr ht hexit x f b

/-- Optimizing approximate likelihoods on a finite mesh with a certified error. -/
theorem mesh_maximum {Θ : Type} (likelihood : Θ → ℝ) {k : ℕ}
    (point : Fin k → Θ) (computed : Fin k → ℝ) (best : Fin k) (ε : ℝ)
    (hmesh : ∀ θ, ∃ j, |likelihood θ - likelihood (point j)| ≤ ε / 4)
    (hnumeric : ∀ j, |likelihood (point j) - computed j| ≤ ε / 4)
    (hbest : ∀ j, computed j ≤ computed best) :
    ∀ θ, likelihood θ ≤ likelihood (point best) + ε := by
  intro θ
  obtain ⟨j, h⟩ := hmesh θ
  obtain ⟨_, hθ⟩ := abs_le.mp h
  obtain ⟨_, hj⟩ := abs_le.mp (hnumeric j)
  obtain ⟨hb, _⟩ := abs_le.mp (hnumeric best)
  linarith [hbest j]

/-- Inverse rescaling of rates and forward rescaling of durations preserve each transition. -/
theorem time_rate_symmetry {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : Matrix ι ι ℝ) (r t a : ℝ) (ha : 0 < a) (x y : ι) :
    transition (a⁻¹ • q) (r / a) (a * t) x y = transition q r t x y := by
  have hp : r / a * (a * t) = r*t := by field_simp
  have hs : (r / a)⁻¹ • a⁻¹ • q = r⁻¹ • q := by
    rw [smul_smul, inv_div, div_mul_eq_mul_div, mul_inv_cancel₀ ha.ne', one_div]
  simp only [transition, transitionTerm, hp, hs]

/-- The contact kernel depends only on the product of its two parameters. -/
theorem susceptibility_symmetry (contact susceptibility r : ℝ) (hr : 0 < r) :
    contactTransmission (r * contact) (susceptibility / r) =
      contactTransmission contact susceptibility := by
  unfold contactTransmission
  field_simp

end Polymorphism
