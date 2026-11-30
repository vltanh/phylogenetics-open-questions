import CherryBounds.Model
import CherryBounds.Orbits
import CherryBounds.Pooling
import CherryBounds.Binary
import CherryBounds.JukesCantor

namespace CherryBounds
noncomputable section
open Finset
universe u v w
variable {G : Type u} {R : Type v} {Ω : Type w}
variable [AddCommGroup G] [Fintype G] [DecidableEq G]
variable [Fintype R] [DecidableEq R] [Fintype Ω]

theorem marginal_likelihood_factorization (n : G → R → G → ℕ)
    (q : G → ℝ) (s : R → ℝ) :
    (∏ d, ∏ r, (q d*s r)^(cellCount n d r)) =
      likelihood (pairCount n) q * likelihood (outsideCount n) s := by
  simp_rw [mul_pow, prod_mul_distrib]
  rw [prod_mul_distrib]
  congr 1
  · unfold likelihood pairCount
    apply prod_congr rfl
    intro d hd
    exact prod_pow_eq_pow_sum univ (fun r => cellCount n d r) (q d)
  · rw [prod_comm]
    unfold likelihood outsideCount
    apply prod_congr rfl
    intro r hr
    exact prod_pow_eq_pow_sum univ (fun d => cellCount n d r) (s r)

theorem factored_symmetric_bound (hG : ∀ d : G, d+d=0)
    (n : G → R → G → ℕ) (p : G → R → G → ℝ) (q : G → ℝ) (s : R → ℝ)
    (hp : ∀ d r g, 0 ≤ p d r g)
    (hmass : ∀ d r, ∑ g, p d r g = q d*s r)
    (hsym : ∀ d r g, p d r (g+d) = p d r g) :
    fullLikelihood n p ≤
      likelihood (pairCount n) q * likelihood (outsideCount n) s * cherryCorrection n := by
  have hcell : ∀ d r, likelihood (n d r) (p d r) ≤
      (q d*s r)^(cellCount n d r)*correction (n d r) (translate d) := by
    intro d r
    exact symmetric_mass_bound (n d r) (translate d) (translate_involutive d (hG d))
      (p d r) (q d*s r) (hp d r) (hmass d r) (hsym d r)
  have hprod : fullLikelihood n p ≤
      ∏ d, ∏ r, (q d*s r)^(cellCount n d r)*correction (n d r) (translate d) := by
    apply prod_le_prod
    · intro d hd
      exact prod_nonneg (fun r hr => likelihood_nonnegative (n d r) (hp d r))
    · intro d hd
      exact prod_le_prod (fun r hr => likelihood_nonnegative (n d r) (hp d r))
        (fun r hr => hcell d r)
  have he : (∏ d, ∏ r, (q d*s r)^(cellCount n d r)*correction (n d r) (translate d)) =
      (∏ d, ∏ r, (q d*s r)^(cellCount n d r)) * cherryCorrection n := by
    simp only [cherryCorrection, prod_mul_distrib]
  rw [he, marginal_likelihood_factorization] at hprod
  exact hprod

/-- The all-taxon bound for the explicitly generated two-edge cherry. No
independence of marginal data is assumed: its mass identity is proved above. -/
theorem cherry_likelihood_bound (hG : ∀ d : G, d+d=0)
    (n : G → R → G → ℕ) (K : G → ℝ) (w : Ω → ℝ)
    (parent : Ω → G) (outside : Ω → R)
    (hK : ∀ g, 0 ≤ K g) (hw : ∀ ω, 0 ≤ w ω) :
    fullLikelihood n (siteMass K w parent outside) ≤
      likelihood (pairCount n) (pairMass K) *
      likelihood (outsideCount n) (outsideMass w outside) * cherryCorrection n := by
  apply factored_symmetric_bound hG n (siteMass K w parent outside)
    (pairMass K) (outsideMass w outside)
  · exact fun d r g => site_nonnegative hK hw parent outside d r g
  · exact cell_mass K w parent outside
  · exact fun d r g => cell_swap K w parent outside d (hG d) r g

theorem relaxed_cells (hG : ∀ d : G, d+d=0)
    (n : G → R → G → ℕ) (q : G → ℝ) (s : R → ℝ)
    (hq : IsProbability q) (hs : IsProbability s) :
    (∀ d r g, 0 ≤ relaxedSite n q s d r g) ∧
    (∀ d r, ∑ g, relaxedSite n q s d r g = q d*s r) ∧
    (∀ d r g, relaxedSite n q s d r (g+d) = relaxedSite n q s d r g) ∧
    (∑ d, ∑ r, ∑ g, relaxedSite n q s d r g) = 1 := by
  have hmass : ∀ d r, ∑ g, relaxedSite n q s d r g = q d*s r := by
    intro d r
    unfold relaxedSite
    rw [← mul_sum, (sym_empirical_probability (n d r) (translate d)).2, mul_one]
  refine ⟨?_, hmass, ?_, ?_⟩
  · intro d r g
    exact mul_nonneg (mul_nonneg (hq.1 d) (hs.1 r))
      ((sym_empirical_probability (n d r) (translate d)).1 g)
  · intro d r g
    unfold relaxedSite
    have hi := sym_empirical_invariant (n d r) (translate d)
      (translate_involutive d (hG d)) g
    change q d*s r*symEmpirical (n d r) (translate d) (translate d g) = _
    rw [hi]
  · simp_rw [hmass, ← mul_sum, hs.2, mul_one]
    exact hq.2

theorem relaxed_likelihood_attainment (n : G → R → G → ℕ)
    (q : G → ℝ) (s : R → ℝ) :
    fullLikelihood n (relaxedSite n q s) =
      likelihood (pairCount n) q * likelihood (outsideCount n) s * cherryCorrection n := by
  unfold fullLikelihood relaxedSite
  simp_rw [likelihood_scale]
  change (∏ d, ∏ r, (q d*s r)^(cellCount n d r)*correction (n d r) (translate d)) = _
  simp only [prod_mul_distrib]
  rw [marginal_likelihood_factorization]
  rfl

/-- Sharpness concerns precisely the mass-and-symmetry relaxation. -/
theorem relaxation_exact (hG : ∀ d : G, d+d=0)
    (n : G → R → G → ℕ) (q : G → ℝ) (s : R → ℝ)
    (hq : IsProbability q) (hs : IsProbability s) :
    IsGreatest {L : ℝ | ∃ p : G → R → G → ℝ,
      (∀ d r g, 0 ≤ p d r g) ∧
      (∀ d r, ∑ g, p d r g = q d*s r) ∧
      (∀ d r g, p d r (g+d) = p d r g) ∧ L = fullLikelihood n p}
      (likelihood (pairCount n) q * likelihood (outsideCount n) s * cherryCorrection n) := by
  have hr := relaxed_cells hG n q s hq hs
  constructor
  · exact ⟨relaxedSite n q s,hr.1,hr.2.1,hr.2.2.1,
      (relaxed_likelihood_attainment n q s).symm⟩
  · rintro L ⟨p,hp,hmass,hsym,rfl⟩
    exact factored_symmetric_bound hG n p q s hp hmass hsym

/-- Instantiation with independent increments on every remaining tree edge.
The path/observation functions may describe any number of outside leaves. -/
theorem tree_increment_bound {E : Type*} [Fintype E] [DecidableEq E]
    (hG : ∀ d : G, d+d=0) (n : G → R → G → ℕ)
    (K : G → ℝ) (edgeK : E → G → ℝ)
    (parent : (E → G) → G) (outside : (E → G) → R)
    (hK : IsProbability K) (he : ∀ e, IsProbability (edgeK e)) :
    (∑ d, ∑ r, ∑ g, siteMass K (edgeAssignmentMass edgeK) parent outside d r g) = 1 ∧
    fullLikelihood n (siteMass K (edgeAssignmentMass edgeK) parent outside) ≤
      likelihood (pairCount n) (pairMass K) *
      likelihood (outsideCount n) (outsideMass (edgeAssignmentMass edgeK) outside) *
      cherryCorrection n := by
  have hw := edge_assignment_probability edgeK he
  exact ⟨site_total hK hw parent outside,
    cherry_likelihood_bound hG n K (edgeAssignmentMass edgeK) parent outside hK.1 hw.1⟩

/-- Combining the exact cherry correction with a certified two-leaf bound and
any recursively certified bound for the outside tree. -/
theorem pruning_certificate (hG : ∀ d : G, d+d=0)
    (n : G → R → G → ℕ) (K : G → ℝ) (w : Ω → ℝ)
    (parent : Ω → G) (outside : Ω → R)
    (hK : IsProbability K) (hw : IsProbability w)
    (B U incumbent : ℝ)
    (hB : likelihood (pairCount n) (pairMass K) ≤ B)
    (hU : likelihood (outsideCount n) (outsideMass w outside) ≤ U)
    (hcut : B*U*cherryCorrection n < incumbent) :
    fullLikelihood n (siteMass K w parent outside) < incumbent := by
  have hb := cherry_likelihood_bound hG n K w parent outside hK.1 hw.1
  have hp0 : 0 ≤ likelihood (pairCount n) (pairMass K) :=
    likelihood_nonnegative _ (pair_probability hK).1
  have hs0 : 0 ≤ likelihood (outsideCount n) (outsideMass w outside) :=
    likelihood_nonnegative _ (outside_probability hw outside).1
  have hB0 : 0 ≤ B := hp0.trans hB
  have hc0 : 0 ≤ cherryCorrection n := by
    apply prod_nonneg
    intro d hd
    exact prod_nonneg (fun r hr => (correction_bounds (n d r) (translate d)).1)
  have hm : likelihood (pairCount n) (pairMass K) *
      likelihood (outsideCount n) (outsideMass w outside) ≤ B*U :=
    mul_le_mul hB hU hs0 hB0
  exact (hb.trans (mul_le_mul_of_nonneg_right hm hc0)).trans_lt hcut

theorem four_state_cherry_bound (n : DNA → R → DNA → ℕ)
    (K : DNA → ℝ) (w : Ω → ℝ) (parent : Ω → DNA) (outside : Ω → R)
    (hK : IsProbability K) (hw : IsProbability w) :
    fullLikelihood n (siteMass K w parent outside) ≤
      likelihood (pairCount n) (pairMass K) *
      likelihood (outsideCount n) (outsideMass w outside) * cherryCorrection n := by
  exact cherry_likelihood_bound dna_exponent_two n K w parent outside hK.1 hw.1

end
end CherryBounds
