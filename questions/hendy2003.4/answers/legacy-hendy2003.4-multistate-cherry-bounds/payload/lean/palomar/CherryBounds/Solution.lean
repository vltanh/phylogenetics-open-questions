import CherryBounds.Main

namespace CherryBoundsChallenge
noncomputable section
open Finset CherryBounds
universe u v w

section ModelTargets
variable {G : Type u} {Ω : Type v} {R : Type w}
variable [AddCommGroup G] [Fintype G] [Fintype Ω] [Fintype R]
variable [DecidableEq G] [DecidableEq R]

theorem edge_assignment_probability {E : Type*} [Fintype E] [DecidableEq E]
    (K : E → G → ℝ) (hK : ∀ e, IsProbability (K e)) :
    IsProbability (edgeAssignmentMass K) := by
  apply CherryBounds.edge_assignment_probability <;> assumption

theorem generative_eq_pruning (K : G → ℝ) (w : Ω → ℝ)
    (parent : Ω → G) (outside : Ω → R) (d : G) (r : R) (g : G) :
    generativeMass K w parent outside d r g = siteMass K w parent outside d r g := by
  apply CherryBounds.generative_eq_pruning <;> assumption

theorem site_nonnegative {K : G → ℝ} {w : Ω → ℝ}
    (hK : ∀ g, 0 ≤ K g) (hw : ∀ ω, 0 ≤ w ω)
    (parent : Ω → G) (outside : Ω → R) (d : G) (r : R) (g : G) :
    0 ≤ siteMass K w parent outside d r g := by
  apply CherryBounds.site_nonnegative <;> assumption

theorem pair_probability {K : G → ℝ} (hK : IsProbability K) :
    IsProbability (pairMass K) := by
  apply CherryBounds.pair_probability <;> assumption

theorem outside_probability {w : Ω → ℝ} (hw : IsProbability w)
    (outside : Ω → R) : IsProbability (outsideMass w outside) := by
  apply CherryBounds.outside_probability <;> assumption

theorem cell_mass (K : G → ℝ) (w : Ω → ℝ)
    (parent : Ω → G) (outside : Ω → R) (d : G) (r : R) :
    ∑ g, siteMass K w parent outside d r g =
      pairMass K d * outsideMass w outside r := by
  apply CherryBounds.cell_mass <;> assumption

theorem cell_swap (K : G → ℝ) (w : Ω → ℝ)
    (parent : Ω → G) (outside : Ω → R) (d : G) (hd : d+d=0)
    (r : R) (g : G) :
    siteMass K w parent outside d r (g+d) = siteMass K w parent outside d r g := by
  apply CherryBounds.cell_swap <;> assumption

theorem site_total {K : G → ℝ} {w : Ω → ℝ}
    (hK : IsProbability K) (hw : IsProbability w)
    (parent : Ω → G) (outside : Ω → R) :
    ∑ d, ∑ r, ∑ g, siteMass K w parent outside d r g = 1 := by
  apply CherryBounds.site_total <;> assumption

theorem autocorrelation_gap (K : G → ℝ) (d : G) :
    ∑ g, (K g - K (g+d))^2 = 2 * (pairMass K 0 - pairMass K d) := by
  apply CherryBounds.autocorrelation_gap <;> assumption

theorem pair_root_dominates {K : G → ℝ} (hK : IsProbability K) :
    RootDominates (0:G) (pairMass K) := by
  apply CherryBounds.pair_root_dominates <;> assumption

theorem kimura_probability (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b+c+d=1) : IsProbability (kimuraKernel a b c d) := by
  apply CherryBounds.kimura_probability <;> assumption

theorem jc_probability (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsProbability (jcKernel θ) := by
  apply CherryBounds.jc_probability <;> assumption

theorem k2p_probability (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+2*c=1) :
    IsProbability (k2pKernel a b c) := by
  apply CherryBounds.k2p_probability <;> assumption

end ModelTargets

section LikelihoodTargets
variable {I : Type u} [Fintype I]

theorem likelihood_score_certificate (n : I → ℕ) (p q : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hqpos : ∀ i, n i ≠ 0 → 0 < q i)
    (hscore : ∑ i, (n i:ℝ)*p i/q i ≤ (countTotal n:ℝ)) :
    likelihood n p ≤ likelihood n q := by
  apply CherryBounds.likelihood_score_certificate <;> assumption

end LikelihoodTargets

section OrbitsTargets
variable {I : Type u} [Fintype I] [Nonempty I]

theorem symmetric_likelihood_maximum (n : I → ℕ) (τ : Equiv.Perm I)
    (hτ : Function.Involutive τ) (p : I → ℝ)
    (hp : IsProbability p) (hpsym : ∀ i, p (τ i) = p i) :
    likelihood n p ≤ correction n τ := by
  apply CherryBounds.symmetric_likelihood_maximum <;> assumption

theorem symmetric_relaxation_attainment (n : I → ℕ) (τ : Equiv.Perm I)
    (hτ : Function.Involutive τ) :
    IsProbability (symEmpirical n τ) ∧
    (∀ i, symEmpirical n τ (τ i) = symEmpirical n τ i) ∧
    likelihood n (symEmpirical n τ) = correction n τ := by
  apply CherryBounds.symmetric_relaxation_attainment <;> assumption

theorem correction_bounds (n : I → ℕ) (τ : Equiv.Perm I) :
    0 ≤ correction n τ ∧ correction n τ ≤ 1 := by
  apply CherryBounds.correction_bounds <;> assumption

theorem symmetric_mass_bound (n : I → ℕ) (τ : Equiv.Perm I)
    (hτ : Function.Involutive τ) (p : I → ℝ) (S : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = S)
    (hpsym : ∀ i, p (τ i) = p i) :
    likelihood n p ≤ S^(countTotal n)*correction n τ := by
  apply CherryBounds.symmetric_mass_bound <;> assumption

end OrbitsTargets

section BinaryTargets


theorem binary_zero_correction (a b : ℕ) :
    correction (binaryCounts a b) (translate (0:ZMod 2)) =
      (1/2:ℝ)^(a+b) * binaryB a b := by
  apply CherryBounds.binary_zero_correction <;> assumption

theorem binary_nonzero_correction (a b : ℕ) :
    correction (binaryCounts a b) (translate (1:ZMod 2)) = (1/2:ℝ)^(a+b) := by
  apply CherryBounds.binary_nonzero_correction <;> assumption

end BinaryTargets

section PoolingTargets
variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]

theorem max_mean_pool_exists (n : I → ℕ) (root : I) :
    ∃ S : Finset I, MaxMeanPool n root S := by
  apply CherryBounds.max_mean_pool_exists <;> assumption

theorem max_mean_pool_certificate (n : I → ℕ) (root : I) (S : Finset I)
    (hn : countTotal n ≠ 0) (hmax : MaxMeanPool n root S) :
    PoolCertificate n root S := by
  apply CherryBounds.max_mean_pool_certificate <;> assumption

theorem pool_distribution_feasible (n : I → ℕ) (root : I) (S : Finset I)
    (hn : countTotal n ≠ 0) (hcert : PoolCertificate n root S) :
    RootDominates root (poolDistribution n S) := by
  apply CherryBounds.pool_distribution_feasible <;> assumption

theorem pooled_relaxation_exact (n : I → ℕ) (root : I) (S : Finset I)
    (hn : countTotal n ≠ 0) (hcert : PoolCertificate n root S) :
    IsGreatest {L : ℝ | ∃ p : I → ℝ, RootDominates root p ∧ L = likelihood n p}
      (pairUpper n S) := by
  apply CherryBounds.pooled_relaxation_exact <;> assumption

end PoolingTargets

section JukesCantorTargets


theorem binomial_floor_maximum (a b : ℕ) (lower p : ℝ)
    (hl0 : 0 < lower) (hl1 : lower < 1) (hp0 : lower ≤ p) (hp1 : p ≤ 1) :
    p^a*(1-p)^b ≤ (clippedRate a b lower)^a*(1-clippedRate a b lower)^b := by
  apply CherryBounds.binomial_floor_maximum <;> assumption

theorem equal_other_factorization {I : Type*} [Fintype I] [DecidableEq I]
    (n : I → ℕ) (root : I) (a b : ℝ) :
    likelihood n (fun i => if i=root then a else b) =
      a^(n root)*b^(otherCount n root) := by
  apply CherryBounds.equal_other_factorization <;> assumption

theorem jc_pair_form (θ : ℝ) (g : DNA) :
    pairMass (jcKernel θ) g =
      if g=0 then (1+3*θ^2)/4 else (1-θ^2)/4 := by
  apply CherryBounds.jc_pair_form <;> assumption

theorem jc_pair_upper (n : DNA → ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    likelihood n (pairMass (jcKernel θ)) ≤ jcPairUpper (n 0) (otherCount n 0) := by
  apply CherryBounds.jc_pair_upper <;> assumption

theorem jc_rate_realization (p : ℝ) (hp0 : (1/4:ℝ) ≤ p) (hp1 : p ≤ 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ (1+3*θ^2)/4=p := by
  apply CherryBounds.jc_rate_realization <;> assumption

theorem jc_pair_exact (n : DNA → ℕ) :
    IsGreatest {L : ℝ | ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      L = likelihood n (pairMass (jcKernel θ))}
      (jcPairUpper (n 0) (otherCount n 0)) := by
  apply CherryBounds.jc_pair_exact <;> assumption

end JukesCantorTargets

section MainTargets
variable {G : Type u} {R : Type v} {Ω : Type w}
variable [AddCommGroup G] [Fintype G] [DecidableEq G]
variable [Fintype R] [DecidableEq R] [Fintype Ω]

theorem marginal_likelihood_factorization (n : G → R → G → ℕ)
    (q : G → ℝ) (s : R → ℝ) :
    (∏ d, ∏ r, (q d*s r)^(cellCount n d r)) =
      likelihood (pairCount n) q * likelihood (outsideCount n) s := by
  apply CherryBounds.marginal_likelihood_factorization <;> assumption

theorem cherry_likelihood_bound (hG : ∀ d : G, d+d=0)
    (n : G → R → G → ℕ) (K : G → ℝ) (w : Ω → ℝ)
    (parent : Ω → G) (outside : Ω → R)
    (hK : ∀ g, 0 ≤ K g) (hw : ∀ ω, 0 ≤ w ω) :
    fullLikelihood n (siteMass K w parent outside) ≤
      likelihood (pairCount n) (pairMass K) *
      likelihood (outsideCount n) (outsideMass w outside) * cherryCorrection n := by
  apply CherryBounds.cherry_likelihood_bound <;> assumption

theorem relaxation_exact (hG : ∀ d : G, d+d=0)
    (n : G → R → G → ℕ) (q : G → ℝ) (s : R → ℝ)
    (hq : IsProbability q) (hs : IsProbability s) :
    IsGreatest {L : ℝ | ∃ p : G → R → G → ℝ,
      (∀ d r g, 0 ≤ p d r g) ∧
      (∀ d r, ∑ g, p d r g = q d*s r) ∧
      (∀ d r g, p d r (g+d) = p d r g) ∧ L = fullLikelihood n p}
      (likelihood (pairCount n) q * likelihood (outsideCount n) s * cherryCorrection n) := by
  apply CherryBounds.relaxation_exact <;> assumption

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
  apply CherryBounds.tree_increment_bound <;> assumption

theorem pruning_certificate (hG : ∀ d : G, d+d=0)
    (n : G → R → G → ℕ) (K : G → ℝ) (w : Ω → ℝ)
    (parent : Ω → G) (outside : Ω → R)
    (hK : IsProbability K) (hw : IsProbability w)
    (B U incumbent : ℝ)
    (hB : likelihood (pairCount n) (pairMass K) ≤ B)
    (hU : likelihood (outsideCount n) (outsideMass w outside) ≤ U)
    (hcut : B*U*cherryCorrection n < incumbent) :
    fullLikelihood n (siteMass K w parent outside) < incumbent := by
  apply CherryBounds.pruning_certificate <;> assumption

theorem four_state_cherry_bound (n : DNA → R → DNA → ℕ)
    (K : DNA → ℝ) (w : Ω → ℝ) (parent : Ω → DNA) (outside : Ω → R)
    (hK : IsProbability K) (hw : IsProbability w) :
    fullLikelihood n (siteMass K w parent outside) ≤
      likelihood (pairCount n) (pairMass K) *
      likelihood (outsideCount n) (outsideMass w outside) * cherryCorrection n := by
  apply CherryBounds.four_state_cherry_bound <;> assumption

end MainTargets

end
end CherryBoundsChallenge
