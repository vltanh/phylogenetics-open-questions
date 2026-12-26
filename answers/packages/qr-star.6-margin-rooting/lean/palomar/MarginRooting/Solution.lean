import MarginRooting.Schedule

open scoped BigOperators Topology
open MeasureTheory ProbabilityTheory Filter

open MarginRooting
namespace MarginRootingChallenge

variable {Γ E Q : Type*} [MeasurableSpace Γ] [Fintype Q] [Nonempty Q]

theorem all_signatures_separated (r s : Root) (hne : r ≠ s) : Contradiction r s := by
  exact MarginRooting.all_signatures_separated r s hne

theorem true_score_le {r : Root} {p f : Outcome → ℝ} {g e τ : ℝ}
    (hp : Population r p g) (hf : Close e p f) (he : 0 ≤ e) (hτ : τ ≤ g) :
    localScore r τ f ≤ 2 * e := by
  exact MarginRooting.true_score_le hp hf he hτ

theorem false_score_ge {r s : Root} {p f : Outcome → ℝ} {g e τ : ℝ}
    (hne : r ≠ s) (hp : Population r p g) (hf : Close e p f) (hg : 0 ≤ g) :
    min g τ - 2 * e ≤ localScore s τ f := by
  exact MarginRooting.false_score_ge hne hp hf hg

theorem local_unique_minimum {r s : Root} {p f : Outcome → ℝ} {g e τ : ℝ}
    (hne : r ≠ s) (hp : Population r p g) (hf : Close e p f)
    (he : 0 ≤ e) (hτ₀ : 4 * e < τ) (hτg : τ ≤ g) :
    localScore r τ f < localScore s τ f := by
  exact MarginRooting.local_unique_minimum hne hp hf he hτ₀ hτg

theorem true_global_score_le {view : E → Q → Root} {r : E}
    {p f : Q → Outcome → ℝ} {g e τ : ℝ}
    (hp : ∀ q, Population (view r q) (p q) g)
    (hf : ∀ q, Close e (p q) (f q)) (he : 0 ≤ e) (hτg : τ ≤ g) :
    globalScore view τ f r ≤ 2 * e := by
  exact MarginRooting.true_global_score_le hp hf he hτg

theorem false_global_score_ge {view : E → Q → Root} {r s : E}
    {p f : Q → Outcome → ℝ} {g e τ : ℝ}
    (hid : RootIdentifying view) (hne : r ≠ s)
    (hp : ∀ q, Population (view r q) (p q) g)
    (hf : ∀ q, Close e (p q) (f q)) (hg : 0 ≤ g) :
    min g τ - 2 * e ≤ globalScore view τ f s := by
  exact MarginRooting.false_global_score_ge hid hne hp hf hg

theorem global_unique_minimum {view : E → Q → Root} {r s : E}
    {p f : Q → Outcome → ℝ} {g e τ : ℝ}
    (hid : RootIdentifying view) (hne : r ≠ s)
    (hp : ∀ q, Population (view r q) (p q) g)
    (hf : ∀ q, Close e (p q) (f q))
    (he : 0 ≤ e) (hτ₀ : 4 * e < τ) (hτg : τ ≤ g) :
    globalScore view τ f r < globalScore view τ f s := by
  exact MarginRooting.global_unique_minimum hid hne hp hf he hτ₀ hτg

theorem global_argmin_correct {view : E → Q → Root} {r s : E}
    {p f : Q → Outcome → ℝ} {g e τ : ℝ}
    (hid : RootIdentifying view)
    (hp : ∀ q, Population (view r q) (p q) g)
    (hf : ∀ q, Close e (p q) (f q))
    (he : 0 ≤ e) (hτ₀ : 4 * e < τ) (hτg : τ ≤ g)
    (hmin : ∀ a, globalScore view τ f s ≤ globalScore view τ f a) : s = r := by
  exact MarginRooting.global_argmin_correct hid hp hf he hτ₀ hτg hmin

theorem five_error_bounds {view : E → Q → Root} {r s : E}
    {p f : Q → Outcome → ℝ} {g e : ℝ}
    (hid : RootIdentifying view) (hne : r ≠ s)
    (hp : ∀ q, Population (view r q) (p q) g)
    (hf : ∀ q, Close e (p q) (f q)) (he : 0 < e) (hg : 5 * e ≤ g) :
    globalScore view (5 * e) f r ≤ 2 * e ∧
      3 * e ≤ globalScore view (5 * e) f s := by
  exact MarginRooting.five_error_bounds hid hne hp hf he hg

theorem kappa_argmin_correct {view : E → Q → Root} {r s : E}
    {p f : Q → Outcome → ℝ} {g e κ : ℝ}
    (hid : RootIdentifying view)
    (hp : ∀ q, Population (view r q) (p q) g)
    (hf : ∀ q, Close e (p q) (f q)) (he : 0 < e) (hκ : 0 < κ)
    (hg : (4 + κ) * e ≤ g)
    (hmin : ∀ a, globalScore view ((4 + κ) * e) f s ≤
      globalScore view ((4 + κ) * e) f a) : s = r := by
  exact MarginRooting.kappa_argmin_correct hid hp hf he hκ hg hmin

theorem iid_coordinate_deviation (ν : Measure Γ) [IsProbabilityMeasure ν]
    (F : Γ → ℝ) (hF : Measurable F) (hbounded : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1)
    (m : ℕ) (hm : 0 < m) (e : ℝ) (he : 0 ≤ e) :
    (iidMeasure ν m).real {w | e ≤ |empiricalMean F m w - populationMean ν F|} ≤
      2 * Real.exp (-2 * (m : ℝ) * e ^ 2) := by
  exact MarginRooting.iid_coordinate_deviation ν F hF hbounded m hm e he

theorem iid_uniform_deviation {I : Type*} [Fintype I]
    (ν : Measure Γ) [IsProbabilityMeasure ν]
    (F : I → Γ → ℝ) (hF : ∀ i, Measurable (F i))
    (hbounded : ∀ i x, F i x ∈ Set.Icc (0 : ℝ) 1)
    (m : ℕ) (hm : 0 < m) (e : ℝ) (he : 0 ≤ e) :
    (iidMeasure ν m).real {w | ∃ i, e ≤ |empiricalMean (F i) m w - populationMean ν (F i)|} ≤
      2 * (Fintype.card I : ℝ) * Real.exp (-2 * (m : ℝ) * e ^ 2) := by
  exact MarginRooting.iid_uniform_deviation ν F hF hbounded m hm e he

theorem iid_root_failure_bound (ν : Measure Γ) [IsProbabilityMeasure ν]
    (F : Q → Outcome → Γ → ℝ) (hF : ∀ q i, Measurable (F q i))
    (hbounded : ∀ q i x, F q i x ∈ Set.Icc (0 : ℝ) 1)
    (view : E → Q → Root) (hid : RootIdentifying view) (r : E)
    {g e τ : ℝ} (hp : ∀ q, Population (view r q) (populationFrequencies ν F q) g)
    (he : 0 ≤ e) (hτ₀ : 4 * e < τ) (hτg : τ ≤ g) (m : ℕ) (hm : 0 < m) :
    (iidMeasure ν m).real {w | RootFailure view r τ F m w} ≤
      30 * (Fintype.card Q : ℝ) * Real.exp (-2 * (m : ℝ) * e ^ 2) := by
  exact MarginRooting.iid_root_failure_bound ν F hF hbounded view hid r hp he hτ₀ hτg m hm

theorem confidence_radius_facts (qcount m : ℕ) (hq : 0 < qcount) (hm : 0 < m)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) :
    0 < confidenceRadius qcount m δ ∧
      2 * (m : ℝ) * confidenceRadius qcount m δ ^ 2 =
        Real.log (30 * (qcount : ℝ) / δ) ∧
      30 * (qcount : ℝ) * Real.exp
        (-2 * (m : ℝ) * confidenceRadius qcount m δ ^ 2) = δ := by
  exact MarginRooting.confidence_radius_facts qcount m hq hm hδ hδ₁

theorem confidence_margin_le_gap (qcount m : ℕ) (hq : 0 < qcount) (hm : 0 < m)
    {δ g c : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) (hg : 0 < g) (hc : 0 ≤ c)
    (hbudget : c ^ 2 * Real.log (30 * (qcount : ℝ) / δ) / (2 * g ^ 2) ≤ (m : ℝ)) :
    c * confidenceRadius qcount m δ ≤ g := by
  exact MarginRooting.confidence_margin_le_gap qcount m hq hm hδ hδ₁ hg hc hbudget

theorem iid_root_confidence (ν : Measure Γ) [IsProbabilityMeasure ν]
    (F : Q → Outcome → Γ → ℝ) (hF : ∀ q i, Measurable (F q i))
    (hbounded : ∀ q i x, F q i x ∈ Set.Icc (0 : ℝ) 1)
    (view : E → Q → Root) (hid : RootIdentifying view) (r : E)
    {g δ c : ℝ} (hp : ∀ q, Population (view r q) (populationFrequencies ν F q) g)
    (hg : 0 < g) (hδ : 0 < δ) (hδ₁ : δ < 1) (hc : 4 < c)
    (m : ℕ) (hm : 0 < m)
    (hbudget : c ^ 2 * Real.log (30 * (Fintype.card Q : ℝ) / δ) /
      (2 * g ^ 2) ≤ (m : ℝ)) :
    (iidMeasure ν m).real
      {w | RootFailure view r (c * confidenceRadius (Fintype.card Q) m δ) F m w} ≤ δ := by
  exact MarginRooting.iid_root_confidence ν F hF hbounded view hid r hp hg hδ hδ₁ hc m hm hbudget

theorem iid_root_confidence_five (ν : Measure Γ) [IsProbabilityMeasure ν]
    (F : Q → Outcome → Γ → ℝ) (hF : ∀ q i, Measurable (F q i))
    (hbounded : ∀ q i x, F q i x ∈ Set.Icc (0 : ℝ) 1)
    (view : E → Q → Root) (hid : RootIdentifying view) (r : E)
    {g δ : ℝ} (hp : ∀ q, Population (view r q) (populationFrequencies ν F q) g)
    (hg : 0 < g) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (m : ℕ) (hm : 0 < m)
    (hbudget : 25 * Real.log (30 * (Fintype.card Q : ℝ) / δ) /
      (2 * g ^ 2) ≤ (m : ℝ)) :
    (iidMeasure ν m).real
      {w | RootFailure view r (5 * confidenceRadius (Fintype.card Q) m δ) F m w} ≤ δ := by
  exact MarginRooting.iid_root_confidence_five ν F hF hbounded view hid r hp hg hδ hδ₁ m hm hbudget

theorem iid_root_consistent (ν : Measure Γ) [IsProbabilityMeasure ν]
    (F : Q → Outcome → Γ → ℝ) (hF : ∀ q i, Measurable (F q i))
    (hbounded : ∀ q i x, F q i x ∈ Set.Icc (0 : ℝ) 1)
    (view : E → Q → Root) (hid : RootIdentifying view) (r : E)
    {g : ℝ} (hp : ∀ q, Population (view r q) (populationFrequencies ν F q) g)
    (hg : 0 < g) (δ : ℕ → ℝ) (hδ : ∀ m, 0 < δ m ∧ δ m < 1)
    (hδzero : Tendsto δ atTop (𝓝 0))
    (hradius : Tendsto
      (fun m => confidenceRadius (Fintype.card Q) m (δ m)) atTop (𝓝 0)) :
    Tendsto (fun m => (iidMeasure ν m).real
      {w | RootFailure view r (5 * confidenceRadius (Fintype.card Q) m (δ m)) F m w})
      atTop (𝓝 0) := by
  exact MarginRooting.iid_root_consistent ν F hF hbounded view hid r hp hg δ hδ hδzero hradius

theorem polynomial_confidence_valid {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) (m : ℕ) :
    0 < δ / ((m : ℝ) + 1) ^ 2 ∧ δ / ((m : ℝ) + 1) ^ 2 < 1 := by
  exact MarginRooting.polynomial_confidence_valid hδ hδ₁ m

theorem polynomial_confidence_vanishes (δ : ℝ) :
    Tendsto (fun m : ℕ => δ / ((m : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
  exact MarginRooting.polynomial_confidence_vanishes δ

theorem polynomial_confidence_radius_vanishes (qcount : ℕ) (hq : 0 < qcount)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m : ℕ => confidenceRadius qcount m (δ / ((m : ℝ) + 1) ^ 2))
      atTop (𝓝 0) := by
  exact MarginRooting.polynomial_confidence_radius_vanishes qcount hq hδ

theorem iid_root_consistent_polynomial (ν : Measure Γ) [IsProbabilityMeasure ν]
    (F : Q → Outcome → Γ → ℝ) (hF : ∀ q i, Measurable (F q i))
    (hbounded : ∀ q i x, F q i x ∈ Set.Icc (0 : ℝ) 1)
    (view : E → Q → Root) (hid : RootIdentifying view) (r : E)
    {g δ : ℝ} (hp : ∀ q, Population (view r q) (populationFrequencies ν F q) g)
    (hg : 0 < g) (hδ : 0 < δ) (hδ₁ : δ < 1) :
    Tendsto (fun m => (iidMeasure ν m).real
      {w | RootFailure view r
        (5 * confidenceRadius (Fintype.card Q) m (δ / ((m : ℝ) + 1) ^ 2)) F m w})
      atTop (𝓝 0) := by
  exact MarginRooting.iid_root_consistent_polynomial ν F hF hbounded view hid r hp hg hδ hδ₁

end MarginRootingChallenge
