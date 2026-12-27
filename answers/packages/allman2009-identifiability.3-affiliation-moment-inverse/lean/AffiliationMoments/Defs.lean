import Mathlib

noncomputable section

/-!
Finite population moments of the binary affiliation random-graph model.
The latent labels are iid with probabilities `p`; conditional edges are independent,
with mean `b + δ` for equal labels and `b` otherwise.  All indices in an observed
motif are distinct vertices; latent labels may coincide.
-/
namespace AffiliationMoments

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def powerSum (p : ι → ℝ) (k : ℕ) : ℝ := ∑ i, p i ^ k

noncomputable def conn (b δ : ℝ) (i j : ι) : ℝ :=
  b + if i = j then δ else 0

noncomputable def degree (p : ι → ℝ) (b δ : ℝ) (i : ι) : ℝ :=
  ∑ j, p j * conn b δ i j

/-- The k-edge star, after summing its independent leaf labels. -/
noncomputable def star (p : ι → ℝ) (b δ : ℝ) (k : ℕ) : ℝ :=
  ∑ i, p i * degree p b δ i ^ k

/-- A three-edge path, after summing its two endpoint labels. -/
noncomputable def path3 (p : ι → ℝ) (b δ : ℝ) : ℝ :=
  ∑ i, ∑ j, p i * p j * degree p b δ i * degree p b δ j * conn b δ i j

/-- Two edges with a common vertex, centered at an arbitrary observable c. -/
noncomputable def centeredWedge (p : ι → ℝ) (b δ c : ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, p i * p j * p k *
    (conn b δ i j - c) * (conn b δ i k - c)

noncomputable def centeredTriangle (p : ι → ℝ) (b δ c : ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, p i * p j * p k *
    (conn b δ i j - c) * (conn b δ j k - c) * (conn b δ k i - c)

noncomputable def centeredCycle4 (p : ι → ℝ) (b δ c : ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, p i * p j * p k * p l *
    (conn b δ i j - c) * (conn b δ j k - c) *
    (conn b δ k l - c) * (conn b δ l i - c)

/-- The k-edge star with every edge centered at c. -/
noncomputable def centeredStar (p : ι → ℝ) (b δ c : ℝ) (k : ℕ) : ℝ :=
  ∑ i, p i * (∑ j, p j * (conn b δ i j - c)) ^ k

noncomputable def degreeVariance (p : ι → ℝ) (b δ : ℝ) : ℝ :=
  star p b δ 2 - star p b δ 1 ^ 2

/-- The nonuniform branch of the observable out-group inverse. -/
noncomputable def nonuniformBeta (p : ι → ℝ) (b δ : ℝ) : ℝ :=
  (star p b δ 3 - path3 p b δ) / degreeVariance p b δ

/-- Evaluates the centered-triangle / centered-wedge inverse at a candidate b. -/
noncomputable def recoverDelta (p : ι → ℝ) (b δ c : ℝ) : ℝ :=
  centeredTriangle p b δ c / centeredWedge p b δ c

/-- The uniform branch uses observable mean-centered third and fourth cycles. -/
noncomputable def uniformU (p : ι → ℝ) (b δ : ℝ) : ℝ :=
  centeredCycle4 p b δ (star p b δ 1) /
    centeredTriangle p b δ (star p b δ 1)

noncomputable def uniformQ (p : ι → ℝ) (b δ : ℝ) : ℝ :=
  1 + centeredTriangle p b δ (star p b δ 1) ^ 4 /
    centeredCycle4 p b δ (star p b δ 1) ^ 3

/-- Uniform means all positive-probability latent groups have the same mass. -/
def Uniform (p : ι → ℝ) : Prop := ∀ i j, p i = p j

/-- Observable four-vertex decoder, with an exact uniform/nonuniform branch. -/
noncomputable def recoverBeta (p : ι → ℝ) (b δ : ℝ) : ℝ :=
  if degreeVariance p b δ = 0 then star p b δ 1 - uniformU p b δ
  else nonuniformBeta p b δ

noncomputable def recoverAlpha (p : ι → ℝ) (b δ : ℝ) : ℝ :=
  recoverBeta p b δ + recoverDelta p b δ (recoverBeta p b δ)

/-- Equality of observable expectations using at most four distinct vertices.
Each centered function is a polynomial whose coefficients are uncentered motifs.
The definition contains no latent-parameter equality or identifiability assumption. -/
def SameFourData {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : ι → ℝ) (b δ : ℝ) (q : κ → ℝ) (b' δ' : ℝ) : Prop :=
  (∀ k ≤ 3, star p b δ k = star q b' δ' k) ∧
  path3 p b δ = path3 q b' δ' ∧
  (∀ c, centeredWedge p b δ c = centeredWedge q b' δ' c) ∧
  (∀ c, centeredTriangle p b δ c = centeredTriangle q b' δ' c) ∧
  (∀ c, centeredCycle4 p b δ c = centeredCycle4 q b' δ' c)

end AffiliationMoments
