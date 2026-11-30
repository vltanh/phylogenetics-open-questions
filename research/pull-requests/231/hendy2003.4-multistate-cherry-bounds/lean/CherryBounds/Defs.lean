import Mathlib

/-! Literal shared definitions for the independent challenge. -/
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
