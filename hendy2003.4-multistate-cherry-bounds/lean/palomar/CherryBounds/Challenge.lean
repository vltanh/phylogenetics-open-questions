import Mathlib

/-! Independent statement specification. Only the Challenge contains intentional
proof placeholders. Implementation and Solution are complete uncompiled drafts. -/
namespace CherryBounds
noncomputable section
open Finset
universe u v w
-- BEGIN SHARED DEFINITIONS
def countTotal {I : Type u} [Fintype I] (n : I → ℕ) : ℕ := ∑ i, n i

def likelihood {I : Type u} [Fintype I] (n : I → ℕ) (p : I → ℝ) : ℝ :=
  ∏ i, p i ^ n i

def IsProbability {I : Type u} [Fintype I] (p : I → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def edgeAssignmentMass {E : Type u} {G : Type v} [Fintype E]
    (K : E → G → ℝ) (z : E → G) : ℝ := ∏ e, K e (z e)

def pathSum {E : Type u} {G : Type v} [AddCommGroup G]
    (z : E → G) (path : Finset E) : G := ∑ e ∈ path, z e

abbrev DNA := ZMod 2 × ZMod 2

def kimuraKernel (a b c d : ℝ) (g : DNA) : ℝ :=
  if g = (0,0) then a else if g = (1,0) then b
  else if g = (0,1) then c else d

def jcKernel (θ : ℝ) : DNA → ℝ :=
  kimuraKernel ((1+3*θ)/4) ((1-θ)/4) ((1-θ)/4) ((1-θ)/4)

def k2pKernel (a b c : ℝ) : DNA → ℝ := kimuraKernel a b c c

def symCount {I : Type u} (n : I → ℕ) (τ : Equiv.Perm I) (i : I) : ℝ :=
  (n i : ℝ) + n (τ i)

def symEmpirical {I : Type u} [Fintype I] (n : I → ℕ)
    (τ : Equiv.Perm I) (i : I) : ℝ :=
  if countTotal n = 0 then 1 / (Fintype.card I : ℝ)
  else symCount n τ i / (2 * (countTotal n : ℝ))

def correction {I : Type u} [Fintype I] (n : I → ℕ) (τ : Equiv.Perm I) : ℝ :=
  likelihood n (symEmpirical n τ)

/-- Translation in a finite additive group; this is an involution when d+d=0. -/
def translate {G : Type u} [AddCommGroup G] (d : G) : Equiv.Perm G where
  toFun g := g + d
  invFun g := g - d
  left_inv g := by simp
  right_inv g := by simp

/-- Autocorrelation of the common cherry-arm increment distribution. -/
def pairMass {G : Type u} [Fintype G] [AddCommGroup G]
    (K : G → ℝ) (d : G) : ℝ := ∑ u, K u * K (u + d)

/-- The latent state records all non-cherry increments and the ancestral state.
`parent` is the cherry-parent state relative to an outside reference leaf;
`outside` is the remaining relative leaf pattern. -/
def outsideMass {Ω : Type u} {R : Type v} [Fintype Ω] [DecidableEq R]
    (w : Ω → ℝ) (outside : Ω → R) (r : R) : ℝ :=
  ∑ ω, if outside ω = r then w ω else 0

/-- An explicit pruning sum, with two independent identical cherry transitions. -/
def siteMass {G : Type u} {Ω : Type v} {R : Type w}
    [AddCommGroup G] [Fintype Ω] [DecidableEq R]
    (K : G → ℝ) (w : Ω → ℝ) (parent : Ω → G) (outside : Ω → R)
    (d : G) (r : R) (g : G) : ℝ :=
  ∑ ω, if outside ω = r then
    w ω * K (g - parent ω) * K (g - parent ω + d) else 0

/-- The same probability written as a finite experiment: sample the latent
state, then the two independent edge increments u and v. -/
def generativeMass {G : Type u} {Ω : Type v} {R : Type w}
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype Ω] [DecidableEq R]
    (K : G → ℝ) (w : Ω → ℝ) (parent : Ω → G) (outside : Ω → R)
    (d : G) (r : R) (g : G) : ℝ :=
  ∑ ω, ∑ u, ∑ v,
    if outside ω = r ∧ u = g - parent ω ∧ v = u + d
    then w ω * K u * K v else 0

def cellCount {G : Type u} {R : Type v} [Fintype G]
    (n : G → R → G → ℕ) (d : G) (r : R) : ℕ := ∑ g, n d r g

def pairCount {G : Type u} {R : Type v} [Fintype G] [Fintype R]
    (n : G → R → G → ℕ) (d : G) : ℕ := ∑ r, cellCount n d r

def outsideCount {G : Type u} {R : Type v} [Fintype G]
    (n : G → R → G → ℕ) (r : R) : ℕ := ∑ d, cellCount n d r

def fullLikelihood {G : Type u} {R : Type v} [Fintype G] [Fintype R]
    (n : G → R → G → ℕ) (p : G → R → G → ℝ) : ℝ :=
  ∏ d, ∏ r, likelihood (n d r) (p d r)

def cherryCorrection {G : Type u} {R : Type v}
    [Fintype G] [Fintype R] [AddCommGroup G]
    (n : G → R → G → ℕ) : ℝ :=
  ∏ d, ∏ r, correction (n d r) (translate d)

/-- The optimal distribution in the independent cell-orbit relaxation. -/
def relaxedSite {G : Type u} {R : Type v}
    [Fintype G] [AddCommGroup G]
    (n : G → R → G → ℕ) (q : G → ℝ) (s : R → ℝ)
    (d : G) (r : R) (g : G) : ℝ :=
  (q d * s r) * symEmpirical (n d r) (translate d) g

/-- The order relaxation for a two-leaf distribution. -/
def RootDominates {I : Type u} [Fintype I] (root : I) (p : I → ℝ) : Prop :=
  IsProbability p ∧ ∀ i, p i ≤ p root

def poolMean {I : Type u} [Fintype I] (n : I → ℕ) (S : Finset I) : ℝ :=
  (∑ i ∈ S, (n i : ℝ)) / S.card

def poolDistribution {I : Type u} [Fintype I] [DecidableEq I]
    (n : I → ℕ) (S : Finset I) (i : I) : ℝ :=
  if countTotal n = 0 then 1 / (Fintype.card I : ℝ)
  else (if i ∈ S then poolMean n S else (n i : ℝ)) / countTotal n

def PoolCertificate {I : Type u} [Fintype I]
    (n : I → ℕ) (root : I) (S : Finset I) : Prop :=
  root ∈ S ∧ 0 < poolMean n S ∧
  (∀ i ∈ S, i ≠ root → poolMean n S ≤ (n i : ℝ)) ∧
  (∀ i, i ∉ S → (n i : ℝ) ≤ poolMean n S)

/-- Finite, directly checkable condition used by the exhaustive pool selector. -/
def MaxMeanPool {I : Type u} [Fintype I]
    (n : I → ℕ) (root : I) (S : Finset I) : Prop :=
  root ∈ S ∧ ∀ U : Finset I, root ∈ U → poolMean n U ≤ poolMean n S

def pairUpper {I : Type u} [Fintype I] [DecidableEq I]
    (n : I → ℕ) (S : Finset I) : ℝ := likelihood n (poolDistribution n S)

def binaryCounts (a b : ℕ) (g : ZMod 2) : ℕ := if g = 0 then a else b

/-- Hendy--Holland's correction, with integer rather than relative exponents. -/
def binaryB (a b : ℕ) : ℝ :=
  (2*(a:ℝ)/((a:ℝ)+b))^a * (2*(b:ℝ)/((a:ℝ)+b))^b

def clippedRate (a b : ℕ) (lower : ℝ) : ℝ :=
  max lower ((a:ℝ)/((a:ℝ)+b))

def otherCount {I : Type u} [Fintype I] [DecidableEq I]
    (n : I → ℕ) (root : I) : ℕ := ∑ i ∈ univ.erase root, n i

def jcPairUpper (same different : ℕ) : ℝ :=
  let p := clippedRate same different (1/4)
  p^same * ((1-p)/3)^different
-- END SHARED DEFINITIONS
end
end CherryBounds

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
  sorry

theorem generative_eq_pruning (K : G → ℝ) (w : Ω → ℝ)
    (parent : Ω → G) (outside : Ω → R) (d : G) (r : R) (g : G) :
    generativeMass K w parent outside d r g = siteMass K w parent outside d r g := by
  sorry

theorem site_nonnegative {K : G → ℝ} {w : Ω → ℝ}
    (hK : ∀ g, 0 ≤ K g) (hw : ∀ ω, 0 ≤ w ω)
    (parent : Ω → G) (outside : Ω → R) (d : G) (r : R) (g : G) :
    0 ≤ siteMass K w parent outside d r g := by
  sorry

theorem pair_probability {K : G → ℝ} (hK : IsProbability K) :
    IsProbability (pairMass K) := by
  sorry

theorem outside_probability {w : Ω → ℝ} (hw : IsProbability w)
    (outside : Ω → R) : IsProbability (outsideMass w outside) := by
  sorry

theorem cell_mass (K : G → ℝ) (w : Ω → ℝ)
    (parent : Ω → G) (outside : Ω → R) (d : G) (r : R) :
    ∑ g, siteMass K w parent outside d r g =
      pairMass K d * outsideMass w outside r := by
  sorry

theorem cell_swap (K : G → ℝ) (w : Ω → ℝ)
    (parent : Ω → G) (outside : Ω → R) (d : G) (hd : d+d=0)
    (r : R) (g : G) :
    siteMass K w parent outside d r (g+d) = siteMass K w parent outside d r g := by
  sorry

theorem site_total {K : G → ℝ} {w : Ω → ℝ}
    (hK : IsProbability K) (hw : IsProbability w)
    (parent : Ω → G) (outside : Ω → R) :
    ∑ d, ∑ r, ∑ g, siteMass K w parent outside d r g = 1 := by
  sorry

theorem autocorrelation_gap (K : G → ℝ) (d : G) :
    ∑ g, (K g - K (g+d))^2 = 2 * (pairMass K 0 - pairMass K d) := by
  sorry

theorem pair_root_dominates {K : G → ℝ} (hK : IsProbability K) :
    RootDominates (0:G) (pairMass K) := by
  sorry

theorem kimura_probability (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b+c+d=1) : IsProbability (kimuraKernel a b c d) := by
  sorry

theorem jc_probability (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsProbability (jcKernel θ) := by
  sorry

theorem k2p_probability (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+2*c=1) :
    IsProbability (k2pKernel a b c) := by
  sorry

end ModelTargets

section LikelihoodTargets
variable {I : Type u} [Fintype I]

theorem likelihood_score_certificate (n : I → ℕ) (p q : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hqpos : ∀ i, n i ≠ 0 → 0 < q i)
    (hscore : ∑ i, (n i:ℝ)*p i/q i ≤ (countTotal n:ℝ)) :
    likelihood n p ≤ likelihood n q := by
  sorry

end LikelihoodTargets

section OrbitsTargets
variable {I : Type u} [Fintype I] [Nonempty I]

theorem symmetric_likelihood_maximum (n : I → ℕ) (τ : Equiv.Perm I)
    (hτ : Function.Involutive τ) (p : I → ℝ)
    (hp : IsProbability p) (hpsym : ∀ i, p (τ i) = p i) :
    likelihood n p ≤ correction n τ := by
  sorry

theorem symmetric_relaxation_attainment (n : I → ℕ) (τ : Equiv.Perm I)
    (hτ : Function.Involutive τ) :
    IsProbability (symEmpirical n τ) ∧
    (∀ i, symEmpirical n τ (τ i) = symEmpirical n τ i) ∧
    likelihood n (symEmpirical n τ) = correction n τ := by
  sorry

theorem correction_bounds (n : I → ℕ) (τ : Equiv.Perm I) :
    0 ≤ correction n τ ∧ correction n τ ≤ 1 := by
  sorry

theorem symmetric_mass_bound (n : I → ℕ) (τ : Equiv.Perm I)
    (hτ : Function.Involutive τ) (p : I → ℝ) (S : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = S)
    (hpsym : ∀ i, p (τ i) = p i) :
    likelihood n p ≤ S^(countTotal n)*correction n τ := by
  sorry

end OrbitsTargets

section BinaryTargets


theorem binary_zero_correction (a b : ℕ) :
    correction (binaryCounts a b) (translate (0:ZMod 2)) =
      (1/2:ℝ)^(a+b) * binaryB a b := by
  sorry

theorem binary_nonzero_correction (a b : ℕ) :
    correction (binaryCounts a b) (translate (1:ZMod 2)) = (1/2:ℝ)^(a+b) := by
  sorry

end BinaryTargets

section PoolingTargets
variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]

theorem max_mean_pool_exists (n : I → ℕ) (root : I) :
    ∃ S : Finset I, MaxMeanPool n root S := by
  sorry

theorem max_mean_pool_certificate (n : I → ℕ) (root : I) (S : Finset I)
    (hn : countTotal n ≠ 0) (hmax : MaxMeanPool n root S) :
    PoolCertificate n root S := by
  sorry

theorem pool_distribution_feasible (n : I → ℕ) (root : I) (S : Finset I)
    (hn : countTotal n ≠ 0) (hcert : PoolCertificate n root S) :
    RootDominates root (poolDistribution n S) := by
  sorry

theorem pooled_relaxation_exact (n : I → ℕ) (root : I) (S : Finset I)
    (hn : countTotal n ≠ 0) (hcert : PoolCertificate n root S) :
    IsGreatest {L : ℝ | ∃ p : I → ℝ, RootDominates root p ∧ L = likelihood n p}
      (pairUpper n S) := by
  sorry

end PoolingTargets

section JukesCantorTargets


theorem binomial_floor_maximum (a b : ℕ) (lower p : ℝ)
    (hl0 : 0 < lower) (hl1 : lower < 1) (hp0 : lower ≤ p) (hp1 : p ≤ 1) :
    p^a*(1-p)^b ≤ (clippedRate a b lower)^a*(1-clippedRate a b lower)^b := by
  sorry

theorem equal_other_factorization {I : Type*} [Fintype I] [DecidableEq I]
    (n : I → ℕ) (root : I) (a b : ℝ) :
    likelihood n (fun i => if i=root then a else b) =
      a^(n root)*b^(otherCount n root) := by
  sorry

theorem jc_pair_form (θ : ℝ) (g : DNA) :
    pairMass (jcKernel θ) g =
      if g=0 then (1+3*θ^2)/4 else (1-θ^2)/4 := by
  sorry

theorem jc_pair_upper (n : DNA → ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    likelihood n (pairMass (jcKernel θ)) ≤ jcPairUpper (n 0) (otherCount n 0) := by
  sorry

theorem jc_rate_realization (p : ℝ) (hp0 : (1/4:ℝ) ≤ p) (hp1 : p ≤ 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ (1+3*θ^2)/4=p := by
  sorry

theorem jc_pair_exact (n : DNA → ℕ) :
    IsGreatest {L : ℝ | ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      L = likelihood n (pairMass (jcKernel θ))}
      (jcPairUpper (n 0) (otherCount n 0)) := by
  sorry

end JukesCantorTargets

section MainTargets
variable {G : Type u} {R : Type v} {Ω : Type w}
variable [AddCommGroup G] [Fintype G] [DecidableEq G]
variable [Fintype R] [DecidableEq R] [Fintype Ω]

theorem marginal_likelihood_factorization (n : G → R → G → ℕ)
    (q : G → ℝ) (s : R → ℝ) :
    (∏ d, ∏ r, (q d*s r)^(cellCount n d r)) =
      likelihood (pairCount n) q * likelihood (outsideCount n) s := by
  sorry

theorem cherry_likelihood_bound (hG : ∀ d : G, d+d=0)
    (n : G → R → G → ℕ) (K : G → ℝ) (w : Ω → ℝ)
    (parent : Ω → G) (outside : Ω → R)
    (hK : ∀ g, 0 ≤ K g) (hw : ∀ ω, 0 ≤ w ω) :
    fullLikelihood n (siteMass K w parent outside) ≤
      likelihood (pairCount n) (pairMass K) *
      likelihood (outsideCount n) (outsideMass w outside) * cherryCorrection n := by
  sorry

theorem relaxation_exact (hG : ∀ d : G, d+d=0)
    (n : G → R → G → ℕ) (q : G → ℝ) (s : R → ℝ)
    (hq : IsProbability q) (hs : IsProbability s) :
    IsGreatest {L : ℝ | ∃ p : G → R → G → ℝ,
      (∀ d r g, 0 ≤ p d r g) ∧
      (∀ d r, ∑ g, p d r g = q d*s r) ∧
      (∀ d r g, p d r (g+d) = p d r g) ∧ L = fullLikelihood n p}
      (likelihood (pairCount n) q * likelihood (outsideCount n) s * cherryCorrection n) := by
  sorry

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
  sorry

theorem pruning_certificate (hG : ∀ d : G, d+d=0)
    (n : G → R → G → ℕ) (K : G → ℝ) (w : Ω → ℝ)
    (parent : Ω → G) (outside : Ω → R)
    (hK : IsProbability K) (hw : IsProbability w)
    (B U incumbent : ℝ)
    (hB : likelihood (pairCount n) (pairMass K) ≤ B)
    (hU : likelihood (outsideCount n) (outsideMass w outside) ≤ U)
    (hcut : B*U*cherryCorrection n < incumbent) :
    fullLikelihood n (siteMass K w parent outside) < incumbent := by
  sorry

theorem four_state_cherry_bound (n : DNA → R → DNA → ℕ)
    (K : DNA → ℝ) (w : Ω → ℝ) (parent : Ω → DNA) (outside : Ω → R)
    (hK : IsProbability K) (hw : IsProbability w) :
    fullLikelihood n (siteMass K w parent outside) ≤
      likelihood (pairCount n) (pairMass K) *
      likelihood (outsideCount n) (outsideMass w outside) * cherryCorrection n := by
  sorry

end MainTargets

end
end CherryBoundsChallenge
