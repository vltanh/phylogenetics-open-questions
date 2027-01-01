module

public import CasterGTR.Covariance
public import CasterGTR.CalibrateMatrix
import Caster.Foundations.SiteLawAux

/-! # Recovering pair transition matrices from the columns -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Phylogenetics Wastral Caster Finset Filter Topology

namespace CasterGTR.Calibration

variable {X α : Type*} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
  (σ : SpeciesTree X) {ρ : MSCRateField X} {π : α → ℝ} {Q : Matrix α α ℝ}
  {b : Module.Basis α ℝ (α → ℝ)} {f : α → ℝ}

/-- The transition matrix averaged over the waiting time past divergence. -/
def pathMatrix (ρ : MSCRateField X) (Q : Matrix α α ℝ) (x y : X) : Matrix α α ℝ :=
  Matrix.of fun i j => ∫ t, transition Q (distance σ ρ x y t) i j ∂expMeasure 1

variable (hρ : IsRateLaw (Measure.dirac ()) (fun _ => ρ))

include hρ in
private theorem entry_integrable (hQ : IsRateMatrix Q) (x y : X) (i j : α) :
    Integrable (fun t => transition Q (distance σ ρ x y t) i j) (expMeasure 1) := by
  refine Integrable.of_bound
    (measurable_transition_apply (Q := fun _ => Q) (measurable_distance σ hρ x y)
      (fun _ _ => measurable_const) i j).aestronglyMeasurable 1 ?_
  filter_upwards [ae_nonneg_expMeasure 1] with t ht
  have hp (w : α) : 0 ≤ transition Q (distance σ ρ x y t) i w :=
    Matrix.exp_smul_nonneg hQ.nonneg (distance_nonneg σ hρ x y ht) i w
  rw [Real.norm_eq_abs, abs_of_nonneg (hp j)]
  exact (single_le_sum (fun z _ => hp z) (mem_univ j)).trans_eq (cons_transition_row hQ _ _)

include hρ in
theorem path_row (hQ : IsRateMatrix Q) (x y : X) (i : α) :
    (∑ j, pathMatrix σ ρ Q x y i j) = 1 := by
  simp only [pathMatrix, Matrix.of_apply]
  rw [← integral_finsetSum _ (fun j _ => entry_integrable σ hρ hQ x y i j)]
  simp [cons_transition_row hQ]

include hρ in
theorem path_scales (hQ : IsRateMatrix Q) (hm : ∀ i, Repeated.Mode Q (f i) (b i)) (x y : X) :
    scales b (pathMatrix σ ρ Q x y) (fun i => decay σ ρ (f i) x y) := by
  intro k
  funext i
  simp only [Matrix.mulVec, dotProduct, pathMatrix, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ (fun j _ => (entry_integrable σ hρ hQ x y i j).mul_const (b k j))]
  simp only [(hm k).transition_eq, decay, neg_mul, integral_mul_const]

/-- Observed ordered pairs. -/
def event (i j u v : α) : ℝ := if i = u ∧ j = v then 1 else 0

def empirical (z : ℕ → X → α) (n : ℕ) (x y : X) : Matrix α α ℝ :=
  Matrix.of fun i j => (∑ k ∈ range n, event i j (z k x) (z k y)) / n

def observed (z : ℕ → X → α) (n : ℕ) (x y : X) : Matrix α α ℝ :=
  Matrix.of fun i j => empirical z n x y i j / ∑ u, empirical z n x y i u

variable [MeasurableSpace α] [MeasurableSingletonClass α]

include hρ in
theorem event_mean (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q)
    {x y : X} (hxy : x ≠ y) (i j : α) :
    (∫ z, event i j (z.2 x) (z.2 y) ∂law σ ρ π Q) = π i * pathMatrix σ ρ Q x y i j := by
  rw [pair_law σ hρ hπ hn hQ hrev hxy]
  simp only [pathMatrix, Matrix.of_apply]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [sum_eq_single i]
  · simp [event]
  · intro a _ hai
    simp [event, Ne.symm hai]
  · simp

end CasterGTR.Calibration
