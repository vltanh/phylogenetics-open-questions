import Mathlib

/- Independent theorem-free canonical definitions. -/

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


/-! Finite atomic observations used in the affiliation reconstruction. -/
namespace AffiliationMoments.Atomic

open scoped BigOperators

noncomputable def moment {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (k : ℕ) : ℝ := ∑ i, w i * x i ^ k

noncomputable def expectation {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (P : Polynomial ℝ) : ℝ := ∑ i, w i * P.eval (x i)

noncomputable def massAt {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (a : ℝ) : ℝ := by
  classical
  exact ∑ i, if x i = a then w i else 0

noncomputable def atomSet {ι : Type*} [Fintype ι] (x : ι → ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.image x

noncomputable def vanishing (s : Finset ℝ) : Polynomial ℝ :=
  ∏ a ∈ s, (Polynomial.X - Polynomial.C a)

/-- Multiplicity is encoded as a real integer, so zero-mass labels are excluded later. -/
noncomputable def multiplicity {ι : Type*} [Fintype ι] (p : ι → ℝ) (a : ℝ) : ℝ := by
  classical
  exact ∑ i, if p i = a then (1 : ℝ) else 0

end AffiliationMoments.Atomic

namespace AffiliationMomentsChallenge
open scoped BigOperators
open AffiliationMoments AffiliationMoments.Atomic

section
/- Lemma 2.1: Basic.four_vertex_contrast -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem four_vertex_contrast (p : ι → ℝ) (b δ : ℝ) (hp : ∑ i, p i = 1) :
    star p b δ 3 - path3 p b δ = b * degreeVariance p b δ := by
  sorry
end

section
/- Lemma 2.1: Basic.degreeVariance_eq -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem degreeVariance_eq (p : ι → ℝ) (b δ : ℝ) (hp : ∑ i, p i = 1) :
    degreeVariance p b δ =
      ∑ i, p i * (degree p b δ i - star p b δ 1) ^ 2 := by
  sorry
end

section
/- Lemma 2.1: Basic.variance_pos_of_nonuniform -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem variance_pos_of_nonuniform (p : ι → ℝ) (b δ : ℝ)
    (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 < p i) (hδ : δ ≠ 0)
    (hnon : ¬ Uniform p) : 0 < degreeVariance p b δ := by
  sorry
end

section
/- Theorem 1.1: Basic.nonuniform_beta_inverse -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem nonuniform_beta_inverse (p : ι → ℝ) (b δ : ℝ)
    (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 < p i) (hδ : δ ≠ 0)
    (hnon : ¬ Uniform p) : nonuniformBeta p b δ = b := by
  sorry
end

section
/- Lemma 2.2: Basic.centered_wedge_beta -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem centered_wedge_beta (p : ι → ℝ) (b δ : ℝ) :
    centeredWedge p b δ b = δ ^ 2 * powerSum p 3 := by
  sorry
end

section
/- Lemma 2.2: Basic.centered_triangle_beta -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem centered_triangle_beta (p : ι → ℝ) (b δ : ℝ) :
    centeredTriangle p b δ b = δ ^ 3 * powerSum p 3 := by
  sorry
end

section
/- Lemma 2.2: Basic.centered_star_beta -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem centered_star_beta (p : ι → ℝ) (b δ : ℝ) (k : ℕ) :
    centeredStar p b δ b k = δ ^ k * powerSum p (k + 1) := by
  sorry
end

section
/- Lemma 2.2: Basic.centered_wedge_pos -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem centered_wedge_pos [Nonempty ι] (p : ι → ℝ) (b δ : ℝ)
    (hpos : ∀ i, 0 < p i) (hδ : δ ≠ 0) : 0 < centeredWedge p b δ b := by
  sorry
end

section
/- Lemma 2.2: Basic.delta_inverse -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem delta_inverse [Nonempty ι] (p : ι → ℝ) (b δ : ℝ)
    (hpos : ∀ i, 0 < p i) (hδ : δ ≠ 0) : recoverDelta p b δ b = δ := by
  sorry
end

section
/- Theorem 1.1: Uniform.variance_zero_iff_uniform -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem variance_zero_iff_uniform [Nonempty ι] (p : ι → ℝ) (b δ : ℝ)
    (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 < p i) (hδ : δ ≠ 0) :
    degreeVariance p b δ = 0 ↔ Uniform p := by
  sorry
end

section
/- Lemma 2.3: Uniform.uniform_cycles -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem uniform_cycles (p : ι → ℝ) (b δ t : ℝ)
    (hp : ∑ i, p i = 1) (hu : ∀ i, p i = t)
    (ht : (Fintype.card ι : ℝ) * t = 1) :
    star p b δ 1 = b + δ * t ∧
    centeredTriangle p b δ (star p b δ 1) =
      ((Fintype.card ι : ℝ) - 1) * (δ * t) ^ 3 ∧
    centeredCycle4 p b δ (star p b δ 1) =
      ((Fintype.card ι : ℝ) - 1) * (δ * t) ^ 4 := by
  sorry
end

section
/- Lemma 2.3: Uniform.uniform_inverse -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem uniform_inverse [Nonempty ι] (p : ι → ℝ) (b δ : ℝ)
    (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 < p i) (hδ : δ ≠ 0)
    (hcard : 2 ≤ Fintype.card ι) (hu : Uniform p) :
    star p b δ 1 - uniformU p b δ = b ∧
    uniformQ p b δ = (Fintype.card ι : ℝ) := by
  sorry
end

section
/- Theorem 3.1: AtomicMoments.support_recovered -/
local instance : DecidableEq ℝ := Classical.decEq ℝ
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
theorem support_recovered (w x : ι → ℝ) (v y : κ → ℝ) (s : Finset ℝ)
    (hx : ∀ i, x i ∈ s) (hv : ∀ j, 0 < v j)
    (h : ∀ k, k ≤ 2 * s.card → moment w x k = moment v y k) :
    ∀ j, y j ∈ s := by
  sorry
end

section
/- Theorem 3.1: AtomicMoments.mass_recovered -/
local instance : DecidableEq ℝ := Classical.decEq ℝ
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
theorem mass_recovered (w x : ι → ℝ) (v y : κ → ℝ) (s : Finset ℝ)
    (hx : ∀ i, x i ∈ s) (hv : ∀ j, 0 < v j)
    (h : ∀ k, k ≤ 2 * s.card → moment w x k = moment v y k) :
    ∀ a, massAt w x a = massAt v y a := by
  sorry
end

section
/- Theorem 3.1: AtomicMoments.proportions_recovered -/
local instance : DecidableEq ℝ := Classical.decEq ℝ
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
theorem proportions_recovered (p : ι → ℝ) (q : κ → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (h : ∀ k, k ≤ 2 * (atomSet p).card → moment p p k = moment q q k) :
    ∀ a, multiplicity p a = multiplicity q a := by
  sorry
end

section
/- Theorem 1.1: Main.four_vertex_recovery -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem four_vertex_recovery (p : ι → ℝ) (b δ : ℝ)
    (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 < p i) (hδ : δ ≠ 0)
    (hcard : 2 ≤ Fintype.card ι) :
    recoverBeta p b δ = b ∧ recoverAlpha p b δ = b + δ := by
  sorry
end

section
/- Theorem 2.4: Main.nondegenerate_detected -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem nondegenerate_detected (p : ι → ℝ) (b δ : ℝ)
    (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 < p i) (hδ : δ ≠ 0)
    (hcard : 2 ≤ Fintype.card ι) :
    degreeVariance p b δ ≠ 0 ∨
      centeredTriangle p b δ (star p b δ 1) ≠ 0 := by
  sorry
end

section
/- Theorem 2.4: Main.degenerate_iff -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem degenerate_iff (p : ι → ℝ) (b δ : ℝ)
    (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 < p i)
    (hcard : 2 ≤ Fintype.card ι) :
    (degreeVariance p b δ = 0 ∧ centeredTriangle p b δ (star p b δ 1) = 0) ↔ δ = 0 := by
  sorry
end

section
/- Theorem 1.1: Main.connectivity_identifiable -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem connectivity_identifiable {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (p : ι → ℝ) (b δ : ℝ) (q : κ → ℝ) (b' δ' : ℝ)
    (hp : ∑ i, p i = 1) (hp0 : ∀ i, 0 < p i) (hδ : δ ≠ 0)
    (hi : 2 ≤ Fintype.card ι)
    (hq : ∑ i, q i = 1) (hq0 : ∀ i, 0 < q i) (hδ' : δ' ≠ 0)
    (hk : 2 ≤ Fintype.card κ) (hobs : SameFourData p b δ q b' δ') :
    b = b' ∧ δ = δ' := by
  sorry
end

section
/- Corollary 3.2: Main.centered_star_inverse -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem centered_star_inverse (p : ι → ℝ) (b δ : ℝ) (hδ : δ ≠ 0) (k : ℕ) :
    centeredStar p b δ b k / δ ^ k = powerSum p (k + 1) := by
  sorry
end

section
/- Corollary 3.2: Main.full_affiliation_identifiable -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem full_affiliation_identifiable {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (p : ι → ℝ) (b δ : ℝ) (q : κ → ℝ) (b' δ' : ℝ)
    (hp : ∑ i, p i = 1) (hp0 : ∀ i, 0 < p i) (hδ : δ ≠ 0)
    (hi : 2 ≤ Fintype.card ι)
    (hq : ∑ i, q i = 1) (hq0 : ∀ i, 0 < q i)
    (hk : 2 ≤ Fintype.card κ) (hfour : SameFourData p b δ q b' δ')
    (hstars : ∀ k, k ≤ 2 * (Atomic.atomSet p).card →
      centeredStar p b δ (recoverBeta p b δ) k =
        centeredStar q b' δ' (recoverBeta q b' δ') k) :
    b = b' ∧ δ = δ' ∧ ∀ a, Atomic.multiplicity p a = Atomic.multiplicity q a := by
  sorry
end

end AffiliationMomentsChallenge
