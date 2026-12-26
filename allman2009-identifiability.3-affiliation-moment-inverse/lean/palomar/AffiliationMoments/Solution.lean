import AffiliationMoments.Main

/- Complete uncompiled source proofs of the independent targets. -/
namespace AffiliationMomentsChallenge
open scoped BigOperators
open AffiliationMoments AffiliationMoments.Atomic

section
/- Lemma 2.1: Basic.four_vertex_contrast -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem four_vertex_contrast (p : ι → ℝ) (b δ : ℝ) (hp : ∑ i, p i = 1) :
    star p b δ 3 - path3 p b δ = b * degreeVariance p b δ := by
  exact AffiliationMoments.four_vertex_contrast p b δ hp
end

section
/- Lemma 2.1: Basic.degreeVariance_eq -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem degreeVariance_eq (p : ι → ℝ) (b δ : ℝ) (hp : ∑ i, p i = 1) :
    degreeVariance p b δ =
      ∑ i, p i * (degree p b δ i - star p b δ 1) ^ 2 := by
  exact AffiliationMoments.degreeVariance_eq p b δ hp
end

section
/- Lemma 2.1: Basic.variance_pos_of_nonuniform -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem variance_pos_of_nonuniform (p : ι → ℝ) (b δ : ℝ)
    (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 < p i) (hδ : δ ≠ 0)
    (hnon : ¬ Uniform p) : 0 < degreeVariance p b δ := by
  exact AffiliationMoments.variance_pos_of_nonuniform p b δ hp hpos hδ hnon
end

section
/- Theorem 1.1: Basic.nonuniform_beta_inverse -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem nonuniform_beta_inverse (p : ι → ℝ) (b δ : ℝ)
    (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 < p i) (hδ : δ ≠ 0)
    (hnon : ¬ Uniform p) : nonuniformBeta p b δ = b := by
  exact AffiliationMoments.nonuniform_beta_inverse p b δ hp hpos hδ hnon
end

section
/- Lemma 2.2: Basic.centered_wedge_beta -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem centered_wedge_beta (p : ι → ℝ) (b δ : ℝ) :
    centeredWedge p b δ b = δ ^ 2 * powerSum p 3 := by
  exact AffiliationMoments.centered_wedge_beta p b δ
end

section
/- Lemma 2.2: Basic.centered_triangle_beta -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem centered_triangle_beta (p : ι → ℝ) (b δ : ℝ) :
    centeredTriangle p b δ b = δ ^ 3 * powerSum p 3 := by
  exact AffiliationMoments.centered_triangle_beta p b δ
end

section
/- Lemma 2.2: Basic.centered_star_beta -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem centered_star_beta (p : ι → ℝ) (b δ : ℝ) (k : ℕ) :
    centeredStar p b δ b k = δ ^ k * powerSum p (k + 1) := by
  exact AffiliationMoments.centered_star_beta p b δ k
end

section
/- Lemma 2.2: Basic.centered_wedge_pos -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem centered_wedge_pos [Nonempty ι] (p : ι → ℝ) (b δ : ℝ)
    (hpos : ∀ i, 0 < p i) (hδ : δ ≠ 0) : 0 < centeredWedge p b δ b := by
  exact AffiliationMoments.centered_wedge_pos p b δ hpos hδ
end

section
/- Lemma 2.2: Basic.delta_inverse -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem delta_inverse [Nonempty ι] (p : ι → ℝ) (b δ : ℝ)
    (hpos : ∀ i, 0 < p i) (hδ : δ ≠ 0) : recoverDelta p b δ b = δ := by
  exact AffiliationMoments.delta_inverse p b δ hpos hδ
end

section
/- Theorem 1.1: Uniform.variance_zero_iff_uniform -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem variance_zero_iff_uniform [Nonempty ι] (p : ι → ℝ) (b δ : ℝ)
    (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 < p i) (hδ : δ ≠ 0) :
    degreeVariance p b δ = 0 ↔ Uniform p := by
  exact AffiliationMoments.variance_zero_iff_uniform p b δ hp hpos hδ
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
  exact AffiliationMoments.uniform_cycles p b δ t hp hu ht
end

section
/- Lemma 2.3: Uniform.uniform_inverse -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem uniform_inverse [Nonempty ι] (p : ι → ℝ) (b δ : ℝ)
    (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 < p i) (hδ : δ ≠ 0)
    (hcard : 2 ≤ Fintype.card ι) (hu : Uniform p) :
    star p b δ 1 - uniformU p b δ = b ∧
    uniformQ p b δ = (Fintype.card ι : ℝ) := by
  exact AffiliationMoments.uniform_inverse p b δ hp hpos hδ hcard hu
end

section
/- Theorem 3.1: AtomicMoments.support_recovered -/
local instance : DecidableEq ℝ := Classical.decEq ℝ
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
theorem support_recovered (w x : ι → ℝ) (v y : κ → ℝ) (s : Finset ℝ)
    (hx : ∀ i, x i ∈ s) (hv : ∀ j, 0 < v j)
    (h : ∀ k, k ≤ 2 * s.card → moment w x k = moment v y k) :
    ∀ j, y j ∈ s := by
  exact AffiliationMoments.Atomic.support_recovered w x v y s hx hv h
end

section
/- Theorem 3.1: AtomicMoments.mass_recovered -/
local instance : DecidableEq ℝ := Classical.decEq ℝ
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
theorem mass_recovered (w x : ι → ℝ) (v y : κ → ℝ) (s : Finset ℝ)
    (hx : ∀ i, x i ∈ s) (hv : ∀ j, 0 < v j)
    (h : ∀ k, k ≤ 2 * s.card → moment w x k = moment v y k) :
    ∀ a, massAt w x a = massAt v y a := by
  exact AffiliationMoments.Atomic.mass_recovered w x v y s hx hv h
end

section
/- Theorem 3.1: AtomicMoments.proportions_recovered -/
local instance : DecidableEq ℝ := Classical.decEq ℝ
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
theorem proportions_recovered (p : ι → ℝ) (q : κ → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (h : ∀ k, k ≤ 2 * (atomSet p).card → moment p p k = moment q q k) :
    ∀ a, multiplicity p a = multiplicity q a := by
  exact AffiliationMoments.Atomic.proportions_recovered p q hp hq h
end

section
/- Theorem 1.1: Main.four_vertex_recovery -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem four_vertex_recovery (p : ι → ℝ) (b δ : ℝ)
    (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 < p i) (hδ : δ ≠ 0)
    (hcard : 2 ≤ Fintype.card ι) :
    recoverBeta p b δ = b ∧ recoverAlpha p b δ = b + δ := by
  exact AffiliationMoments.four_vertex_recovery p b δ hp hpos hδ hcard
end

section
/- Theorem 2.4: Main.nondegenerate_detected -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem nondegenerate_detected (p : ι → ℝ) (b δ : ℝ)
    (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 < p i) (hδ : δ ≠ 0)
    (hcard : 2 ≤ Fintype.card ι) :
    degreeVariance p b δ ≠ 0 ∨
      centeredTriangle p b δ (star p b δ 1) ≠ 0 := by
  exact AffiliationMoments.nondegenerate_detected p b δ hp hpos hδ hcard
end

section
/- Theorem 2.4: Main.degenerate_iff -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem degenerate_iff (p : ι → ℝ) (b δ : ℝ)
    (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 < p i)
    (hcard : 2 ≤ Fintype.card ι) :
    (degreeVariance p b δ = 0 ∧ centeredTriangle p b δ (star p b δ 1) = 0) ↔ δ = 0 := by
  exact AffiliationMoments.degenerate_iff p b δ hp hpos hcard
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
  exact AffiliationMoments.connectivity_identifiable p b δ q b' δ' hp hp0 hδ hi hq hq0 hδ' hk hobs
end

section
/- Corollary 3.2: Main.centered_star_inverse -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem centered_star_inverse (p : ι → ℝ) (b δ : ℝ) (hδ : δ ≠ 0) (k : ℕ) :
    centeredStar p b δ b k / δ ^ k = powerSum p (k + 1) := by
  exact AffiliationMoments.centered_star_inverse p b δ hδ k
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
  exact AffiliationMoments.full_affiliation_identifiable p b δ q b' δ' hp hp0 hδ hi hq hq0 hk hfour hstars
end

end AffiliationMomentsChallenge
