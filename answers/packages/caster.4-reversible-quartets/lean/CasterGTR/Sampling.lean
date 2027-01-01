module

public import Caster.Consistency
public import Mathlib.Probability.StrongLaw

/-!
# From population scores to a unique tree

Only the score on each fixed quartet needs the strong law. A common event of
probability one suffices because the taxon set is finite.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology Phylogenetics Wastral Caster
open scoped Classical

namespace CasterGTR

variable {X E Ω : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace E] [MeasurableSpace Ω]
  {σ : SpeciesTree X} {P : Measure Ω}

/-- The weight of each observation may depend on the entire sample of size n. Paper `lem:transfer`. -/
theorem array_unique_of_convergence (hσ : σ.IsBinary) {w : ℕ → ℕ → Ω → QuartetTree X → ℝ}
    {c : QuartetTree X → ℝ}
    (hgap : ∀ q r, Displays (unroot σ.clusters) q → r ∈ q.alternatives → c r < c q)
    (hlim : ∀ q, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ range n, w n i ω q) / n)
      atTop (𝓝 (c q))) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, IsUniqueMax (fun T => ∑ i ∈ range n,
      quartetSupport (w n i ω) T) (unroot σ.clusters) := by
  filter_upwards [ae_all_iff.mpr hlim] with ω hω
  have hev : ∀ᶠ n : ℕ in atTop, ∀ q r, Displays (unroot σ.clusters) q →
      r ∈ q.alternatives → ∑ i ∈ range n, w n i ω r < ∑ i ∈ range n, w n i ω q := by
    refine eventually_all.mpr fun q => eventually_all.mpr fun r => ?_
    by_cases h : Displays (unroot σ.clusters) q ∧ r ∈ q.alternatives
    · filter_upwards [(hω r).eventually_lt (hω q) (hgap q r h.1 h.2),
        eventually_gt_atTop 0] with n hn hn0
      exact fun _ _ => (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn0 : (0 : ℝ) < n)).mp hn
    · exact Eventually.of_forall fun _ hq hr => False.elim (h ⟨hq, hr⟩)
  filter_upwards [hev] with n hn T hT hne
  change ∑ i ∈ range n, quartetSupport (w n i ω) T <
    ∑ i ∈ range n, quartetSupport (w n i ω) (unroot σ.clusters)
  rw [sum_quartetSupport _ (fun i => w n i ω), sum_quartetSupport _ (fun i => w n i ω)]
  exact isUniqueMax_of_quartet_margins hσ (c := fun q => ∑ i ∈ range n, w n i ω q)
    hn T hT hne

/-- Eventual uniqueness from marginal laws of large numbers. -/
theorem unique_of_convergence (hσ : σ.IsBinary) {w : ℕ → Ω → QuartetTree X → ℝ}
    {c : QuartetTree X → ℝ}
    (hgap : ∀ q r, Displays (unroot σ.clusters) q → r ∈ q.alternatives → c r < c q)
    (hlim : ∀ q, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ range n, w i ω q) / n)
      atTop (𝓝 (c q))) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, IsUniqueMax (fun T => ∑ i ∈ range n,
      quartetSupport (w i ω) T) (unroot σ.clusters) :=
  array_unique_of_convergence hσ (w := fun _ => w) hgap hlim

/-- Pairwise independence across loci for each score suffices. Dependence among
the scores of different quartets on one locus is unrestricted. -/
theorem strong_consistency (hσ : σ.IsBinary) {w : ℕ → Ω → QuartetTree X → ℝ}
    (hint : ∀ q, Integrable (fun ω => w 0 ω q) P)
    (hind : ∀ q, Pairwise fun i j => IndepFun (fun ω => w i ω q) (fun ω => w j ω q) P)
    (hid : ∀ q i, IdentDistrib (fun ω => w i ω q) (fun ω => w 0 ω q) P P)
    (hgap : ∀ q r, Displays (unroot σ.clusters) q → r ∈ q.alternatives →
      ∫ ω, w 0 ω r ∂P < ∫ ω, w 0 ω q ∂P) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, IsUniqueMax (fun T => ∑ i ∈ range n,
      quartetSupport (w i ω) T) (unroot σ.clusters) :=
  unique_of_convergence hσ (c := fun q => ∫ ω, w 0 ω q ∂P) hgap fun q =>
    strong_law_ae_real (fun i ω => w i ω q) (hint q) (hind q) (hid q)

/-- The strong law for averages of an integrable score on the product space. -/
theorem iid_average {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ}
    (hm : Measurable f) (hint : Integrable f μ) :
    ∀ᵐ g ∂Measure.infinitePi (fun _ : ℕ => μ),
      Tendsto (fun n : ℕ => (∑ i ∈ range n, f (g i)) / n) atTop (𝓝 (∫ e, f e ∂μ)) := by
  let M := Measure.infinitePi (fun _ : ℕ => μ)
  have mp (i : ℕ) : MeasurePreserving (fun g : ℕ → E => g i) M μ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i
  have same (i : ℕ) : IdentDistrib (fun g : ℕ → E => f (g i)) f M μ := by
    refine ⟨(hm.comp (mp i).measurable).aemeasurable, hm.aemeasurable, ?_⟩
    change M.map (f ∘ fun g : ℕ → E => g i) = _
    rw [← Measure.map_map hm (mp i).measurable, (mp i).map_eq]
  rw [← (same 0).integral_eq]
  refine strong_law_ae_real (μ := M) (fun i g => f (g i)) ((same 0).integrable_iff.mpr hint)
    ?_ (fun i => (same i).trans (same 0).symm)
  intro i j hij
  exact (iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => f)
    (fun _ => hm)).indepFun hij

/-- Integrable scores on the infinite product of the one-locus law. Paper `lem:transfer`. -/
theorem iid_consistency (hσ : σ.IsBinary) {μ : Measure E} [IsProbabilityMeasure μ]
    {w : E → QuartetTree X → ℝ} (hm : ∀ q, Measurable (fun e => w e q))
    (hint : ∀ q, Integrable (fun e => w e q) μ)
    (hgap : ∀ q r, Displays (unroot σ.clusters) q → r ∈ q.alternatives →
      ∫ e, w e r ∂μ < ∫ e, w e q ∂μ) :
    ∀ᵐ g ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ᶠ n in atTop,
      IsUniqueMax (fun T => ∑ i ∈ range n, quartetSupport (w (g i)) T)
        (unroot σ.clusters) := by
  exact unique_of_convergence (P := Measure.infinitePi (fun _ : ℕ => μ)) hσ
    (w := fun i g => w (g i))
    (c := fun q => ∫ e, w e q ∂μ) hgap (fun q => iid_average (hm q) (hint q))

end CasterGTR
