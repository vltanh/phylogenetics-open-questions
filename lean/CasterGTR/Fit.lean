module

public import CasterGTR.Propagation

/-! # A single-column table fitted using one reference taxon -/

@[expose] public noncomputable section

open Finset Filter Topology MeasureTheory Phylogenetics Wastral Caster

namespace CasterGTR.Calibration

variable {X α : Type*} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]

/-- Orientation matters at finite sample sizes. Suppress the reference
and the diagonal before applying the matrix ratio. -/
def value (M : X → X → Matrix α α ℝ) (r x y : X) :=
  if x = r ∨ y = r ∨ x = y then 0 else ratio (M x r) (M x y) (M y r)

def within (K : X → X → ℝ) (x y : X) := (K x y + K y x) / 2

def total (K : X → X → ℝ) (a b c d : X) := within K a b + within K c d

omit [Fintype X] [DecidableEq X] in
theorem total_symmetric (K : X → X → ℝ) : IsQuartetSymmetric (total K) := by
  refine ⟨fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_⟩ <;>
    simp only [total, within] <;> ring

def score (K : X → X → ℝ) (q : QuartetTree X) :=
  Caster.quartetWeight (total K) q id

def atom (z : ℕ → X → α) (n : ℕ) (r : X) (w : X → α) (x y : X) : Matrix α α ℝ :=
  Matrix.of fun i j => event i j (w x) (w y) / ∑ u, empirical z n x r i u

/-- The only fitted arrays here are the tables of each taxon with r.
A missing row contributes zero, as does an inverse at a singular matrix. -/
def site (z : ℕ → X → α) (n : ℕ) (r : X) (w : X → α) (x y : X) :=
  if x = r ∨ y = r ∨ x = y then 0 else
    ratio (observed z n x r) (atom z n r w x y) (observed z n y r)

omit [Fintype X] [DecidableEq X] in
theorem row_equal (z : ℕ → X → α) (n : ℕ) (x r y : X) (i : α) :
    (∑ u, empirical z n x r i u) = ∑ u, empirical z n x y i u := by
  simp only [empirical, Matrix.of_apply, ← sum_div]
  rw [sum_comm, sum_comm (s := univ) (t := range n)]
  exact congrArg (· / (n:ℝ)) (sum_congr rfl fun k _ => by
    by_cases hi : i = z k x <;> simp [event, hi])

omit [Fintype X] [DecidableEq X] in
theorem atom_average (z : ℕ → X → α) (n : ℕ) (r x y : X) :
    (n:ℝ)⁻¹ • (∑ k ∈ range n, atom z n r (z k) x y) = observed z n x y := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, atom, observed,
    Matrix.of_apply, ← sum_div, row_equal z n x r y i]
  unfold empirical
  simp only [Matrix.of_apply]
  ring

omit [Fintype X] in
/-- Paper `lem:matrix`. -/
theorem site_average (z : ℕ → X → α) (n : ℕ) (r x y : X) :
    (∑ k ∈ range n, site z n r (z k) x y) / n = value (observed z n) r x y := by
  by_cases h : x = r ∨ y = r ∨ x = y
  · simp [h, site, value]
  simp only [site, value, h, ↓reduceIte, ratio]
  conv_rhs => arg 1; lhs; rhs; rw [← atom_average z n r x y]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_smul,
    Matrix.trace_sum, smul_eq_mul, div_eq_inv_mul]

omit [Fintype X] in
private theorem total_average (z : ℕ → X → α) (n : ℕ) (r a b c d : X) :
    (∑ k ∈ range n, total (site z n r (z k)) a b c d) / n =
      total (value (observed z n) r) a b c d := by
  simp only [total, within, sum_add_distrib, ← sum_div, ← site_average z n r]
  ring

/-- For every finite sample the mean of the fitted site scores is exactly
the quartet score obtained from empirical conditional frequency matrices. -/
theorem score_average (z : ℕ → X → α) (n : ℕ) (r : X) (q : QuartetTree X) :
    (∑ k ∈ range n, score (site z n r (z k)) q) / n =
      score (value (observed z n) r) q := by
  unfold score Caster.quartetWeight
  rw [← mul_sum, mul_div_assoc, sum_comm, sum_div]
  refine congrArg ((1 / 8 : ℝ) * ·) (sum_congr rfl fun t _ => ?_)
  split
  · exact total_average z n r _ _ _ _
  · simp [*]

omit [Fintype α] [DecidableEq α] in
theorem score_limit {K : ℕ → X → X → ℝ} {J : X → X → ℝ}
    (hc : ∀ x y, Tendsto (fun n => K n x y) atTop (𝓝 (J x y))) (q : QuartetTree X) :
    Tendsto (fun n => score (K n) q) atTop (𝓝 (score J q)) := by
  have h (x y) := ((hc x y).add (hc y x)).div_const (2:ℝ)
  unfold score Caster.quartetWeight
  refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun t _ => ?_)
  split
  · exact (h _ _).add (h _ _)
  · exact tendsto_const_nhds

end CasterGTR.Calibration
