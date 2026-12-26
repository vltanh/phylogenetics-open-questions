import AffiliationMoments.Uniform
import AffiliationMoments.AtomicMoments

namespace AffiliationMoments
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- All positive finite affiliation models with distinct within/between rates admit
an exact four-vertex decoder, with no genericity or distinct-mass restriction. -/
theorem four_vertex_recovery (p : ι → ℝ) (b δ : ℝ)
    (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 < p i) (hδ : δ ≠ 0)
    (hcard : 2 ≤ Fintype.card ι) :
    recoverBeta p b δ = b ∧ recoverAlpha p b δ = b + δ := by
  classical
  have hb : recoverBeta p b δ = b := by
    by_cases hu : Uniform p
    · unfold recoverBeta
      rw [if_pos (variance_zero_uniform p b δ hp hu)]
      exact (uniform_inverse p b δ hp hpos hδ hcard hu).1
    · unfold recoverBeta
      rw [if_neg (ne_of_gt (variance_pos_of_nonuniform p b δ hp hpos hδ hu))]
      exact nonuniform_beta_inverse p b δ hp hpos hδ hu
  refine ⟨hb, ?_⟩
  unfold recoverAlpha
  rw [hb, delta_inverse p b δ hpos hδ]

/-- A nondegenerate affiliation law is visibly different from an Erdos--Renyi law. -/
theorem nondegenerate_detected (p : ι → ℝ) (b δ : ℝ)
    (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 < p i) (hδ : δ ≠ 0)
    (hcard : 2 ≤ Fintype.card ι) :
    degreeVariance p b δ ≠ 0 ∨
      centeredTriangle p b δ (star p b δ 1) ≠ 0 := by
  classical
  by_cases hu : Uniform p
  · right
    let i : ι := Classical.choice inferInstance
    have hmass := uniform_mass p hp hu i
    obtain ⟨hm, h3, h4⟩ := uniform_cycles p b δ (p i) hp (fun j => hu j i) hmass
    rw [h3]
    have hn : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
      have hh : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
      linarith
    exact mul_ne_zero hn (pow_ne_zero 3 (mul_ne_zero hδ (ne_of_gt (hpos i))))
  · exact Or.inl (ne_of_gt (variance_pos_of_nonuniform p b δ hp hpos hδ hu))

/-- The exact observable degeneracy is alpha=beta; group proportions then disappear. -/
theorem degenerate_iff (p : ι → ℝ) (b δ : ℝ)
    (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 < p i)
    (hcard : 2 ≤ Fintype.card ι) :
    (degreeVariance p b δ = 0 ∧ centeredTriangle p b δ (star p b δ 1) = 0) ↔ δ = 0 := by
  constructor
  · rintro ⟨hv, ht⟩
    by_contra hd
    rcases nondegenerate_detected p b δ hp hpos hd hcard with h | h
    · exact h hv
    · exact h ht
  · intro hd
    subst δ
    have hdeg : ∀ i, degree p b 0 i = b := by
      intro i
      simp [degree_eq p b 0 hp i]
    have hs : ∀ k, star p b 0 k = b ^ k := by
      intro k
      simp only [star, hdeg, ← Finset.sum_mul, hp, one_mul]
    constructor
    · simp [degreeVariance, hs]
    · simp [centeredTriangle, hs, conn]

/-- Equality of four-vertex observables implies equality of both connectivity rates,
even when the two models have different, unknown numbers of latent classes. -/
theorem connectivity_identifiable {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (p : ι → ℝ) (b δ : ℝ) (q : κ → ℝ) (b' δ' : ℝ)
    (hp : ∑ i, p i = 1) (hp0 : ∀ i, 0 < p i) (hδ : δ ≠ 0)
    (hi : 2 ≤ Fintype.card ι)
    (hq : ∑ i, q i = 1) (hq0 : ∀ i, 0 < q i) (hδ' : δ' ≠ 0)
    (hk : 2 ≤ Fintype.card κ) (hobs : SameFourData p b δ q b' δ') :
    b = b' ∧ δ = δ' := by
  rcases hobs with ⟨hs, hpath, hw, ht, hc⟩
  have h1 := hs 1 (by omega)
  have h2 := hs 2 (by omega)
  have h3 := hs 3 (by omega)
  have hv : degreeVariance p b δ = degreeVariance q b' δ' := by
    simp only [degreeVariance, h1, h2]
  have hb : recoverBeta p b δ = recoverBeta q b' δ' := by
    simp only [recoverBeta, nonuniformBeta, uniformU, hv, h1, h3, hpath, ht, hc]
  have ha : recoverAlpha p b δ = recoverAlpha q b' δ' := by
    simp only [recoverAlpha, recoverDelta, hb, ht, hw]
  obtain ⟨hpb, hpa⟩ := four_vertex_recovery p b δ hp hp0 hδ hi
  obtain ⟨hqb, hqa⟩ := four_vertex_recovery q b' δ' hq hq0 hδ' hk
  rw [hpb, hqb] at hb
  rw [hpa, hqa] at ha
  exact ⟨hb, by linarith⟩

/-- The centered-star inverse has no additional exceptional locus. -/
theorem centered_star_inverse (p : ι → ℝ) (b δ : ℝ) (hδ : δ ≠ 0) (k : ℕ) :
    centeredStar p b δ b k / δ ^ k = powerSum p (k + 1) := by
  rw [centered_star_beta]
  exact mul_div_cancel_left₀ _ (pow_ne_zero k hδ)

/-- Power sums are the moments of the size-biased distribution on class masses. -/
theorem atomic_moment_probability (p : ι → ℝ) (k : ℕ) :
    Atomic.moment p p k = powerSum p (k + 1) := by
  unfold Atomic.moment powerSum
  apply Finset.sum_congr rfl
  intro i hi
  rw [pow_succ]
  ring

/-- Complete finite recovery, allowing any finite competing number of groups.
The extra stars are centered at the four-vertex decoder, hence are observable.
For r distinct masses, every required motif has at most max(4,2r+1) vertices. -/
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
  have hδ' : δ' ≠ 0 := by
    intro hz
    have hqzero := (degenerate_iff q b' δ' hq hq0 hk).2 hz
    have h1 := hfour.1 1 (by omega)
    have h2 := hfour.1 2 (by omega)
    have hv : degreeVariance p b δ = degreeVariance q b' δ' := by
      simp only [degreeVariance, h1, h2]
    have ht := hfour.2.2.2.1 (star p b δ 1)
    rw [h1] at ht
    have hpzero : degreeVariance p b δ = 0 ∧
        centeredTriangle p b δ (star p b δ 1) = 0 := by
      refine ⟨hv.trans hqzero.1, ?_⟩
      rw [h1]
      exact ht.trans hqzero.2
    exact hδ ((degenerate_iff p b δ hp hp0 hi).1 hpzero)
  obtain ⟨hb, hd⟩ := connectivity_identifiable p b δ q b' δ'
    hp hp0 hδ hi hq hq0 hδ' hk hfour
  have hbp := (four_vertex_recovery p b δ hp hp0 hδ hi).1
  have hbq := (four_vertex_recovery q b' δ' hq hq0 hδ' hk).1
  refine ⟨hb, hd, Atomic.proportions_recovered p q hp0 hq0 ?_⟩
  intro k hk'
  have he := hstars k hk'
  rw [hbp, hbq, centered_star_beta, centered_star_beta, hd] at he
  have he' : powerSum p (k + 1) = powerSum q (k + 1) :=
    mul_left_cancel₀ (pow_ne_zero k hδ') he
  simpa only [atomic_moment_probability] using he'

end AffiliationMoments
