module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace WeightedMaxZ

open scoped BigOperators
noncomputable section

variable {I K A : Type*} [Fintype I] [Fintype K] [Fintype A]

/-- The scalar attenuation factor for one spectral mode. -/
def factor (w : I → ℝ) (d : I → I → ℝ) (r : ℝ) : ℝ :=
  ∑ i, ∑ j, w i * w j * Real.exp (-(r * d i j))

def baseVariance (c : K → ℝ) : ℝ := ∑ k, (c k) ^ 2

def modalVariance (F c : K → ℝ) : ℝ := ∑ k, (c k) ^ 2 * F k

def cloneSupport (w : I → ℝ) (d : I → I → ℝ) : Prop :=
  ∀ i j, 0 < w i → 0 < w j → d i j = 0

def separatedSupport (w : I → ℝ) (d : I → I → ℝ) : Prop :=
  ∃ i j, 0 < w i ∧ 0 < w j ∧ 0 < d i j

/-- A supplied orthonormal spectral description of the centered residue space.
Completeness is the usual finite orthogonal-basis identity, written without divisions.
No tree-covariance conclusion is included among these fields. -/
structure SpectralBasis (A K : Type*) [Fintype A] [Fintype K]
    [DecidableEq A] [DecidableEq K] where
  pi : A → ℝ
  phi : K → A → ℝ
  pi_pos : ∀ a, 0 < pi a
  pi_sum : ∑ a, pi a = 1
  centered : ∀ k, ∑ a, pi a * phi k a = 0
  orthonormal : ∀ k l, ∑ a, pi a * phi k a * phi l a = if k = l then 1 else 0
  complete : ∀ a b, pi a * pi b * (∑ k, phi k a * phi k b) =
    (if a = b then pi a else 0) - pi a * pi b

variable [DecidableEq A] [DecidableEq K]

def mean (B : SpectralBasis A K) (f : A → ℝ) : ℝ := ∑ a, B.pi a * f a

def coefficient (B : SpectralBasis A K) (f : A → ℝ) (k : K) : ℝ :=
  ∑ a, B.pi a * f a * B.phi k a

def iidCovariance (B : SpectralBasis A K) (f g : A → ℝ) : ℝ :=
  (∑ a, B.pi a * f a * g a) - mean B f * mean B g

def spectralGenerator (B : SpectralBasis A K) (rate : K → ℝ) (a b : A) : ℝ :=
  -B.pi b * ∑ k, rate k * B.phi k a * B.phi k b

def equalInputGenerator (B : SpectralBasis A K) (ρ : ℝ) (a b : A) : ℝ :=
  ρ * (B.pi b - if a = b then 1 else 0)

/-- The literal two-taxon joint probability formula supplied by a homogeneous
stationary reversible model. Theorems below are finite algebraic identities in
this formula; the standard CTMC spectral representation is stated in the paper. -/
def pairKernel (B : SpectralBasis A K) (rate : K → ℝ) (t : ℝ) (a b : A) : ℝ :=
  B.pi a * B.pi b *
    (1 + ∑ k, Real.exp (-(rate k * t)) * B.phi k a * B.phi k b)

def pairCovariance (B : SpectralBasis A K) (rate : K → ℝ) (t : ℝ)
    (f g : A → ℝ) : ℝ :=
  ∑ a, ∑ b, (pairKernel B rate t a b - B.pi a * B.pi b) * f a * g b

def rawCovariance (B : SpectralBasis A K) (rate : K → ℝ)
    (w : I → ℝ) (d : I → I → ℝ) (f g : A → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * w j * pairCovariance B rate (d i j) f g

/-- A rooted binary tree with masses at the leaves and lengths on child edges.
Zero lengths permit exact clones and binary representations of polytomies. -/
inductive WTree where
  | tip (mass : ℝ)
  | node (leftLength rightLength : ℝ) (left right : WTree)

/-- A term records its mass and its distance from the current root. -/
def shift (e : ℝ) (xs : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  xs.map (fun p => (p.1, e + p.2))

def leafTerms : WTree → List (ℝ × ℝ)
  | .tip w => [(w, 0)]
  | .node a b L R => shift a (leafTerms L) ++ shift b (leafTerms R)

/-- All cross-subtree pairs, whose tree distance is the sum of the two root depths. -/
def crossTerms (xs ys : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  xs.flatMap (fun x => ys.map (fun y => (x.1 * y.1, x.2 + y.2)))

/-- Literal ordered leaf-pair terms. The identical cross lists account for the
two orientations; each pair has the same numerical mass and distance in either direction. -/
def pairTerms : WTree → List (ℝ × ℝ)
  | .tip w => [(w * w, 0)]
  | .node a b L R =>
    let cross := crossTerms (shift a (leafTerms L)) (shift b (leafTerms R))
    pairTerms L ++ pairTerms R ++ cross ++ cross

def evaluate (r : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p :: ps => p.1 * Real.exp (-(r * p.2)) + evaluate r ps

/-- The actual evaluator stores two reals per active subtree. -/
def treeEval (r : ℝ) : WTree → ℝ × ℝ
  | .tip w => (w, w * w)
  | .node a b L R =>
    let x := treeEval r L
    let y := treeEval r R
    let u := Real.exp (-(r * a)) * x.1
    let v := Real.exp (-(r * b)) * y.1
    (u + v, x.2 + y.2 + 2 * u * v)

def leafCount : WTree → ℕ
  | .tip _ => 1
  | .node _ _ L R => leafCount L + leafCount R

/-- Unit-operation model: one leaf multiplication; at each internal node,
six multiplications, three additions, two negations, two exponential calls. -/
def evalWork : WTree → ℕ
  | .tip _ => 1
  | .node _ _ L R => evalWork L + evalWork R + 13

/-- An explicit reversible DNA transition matrix (K80) at a positive distance. -/
def dnaTransition : Fin 4 → Fin 4 → ℝ :=
  ![![1 / 2, 1 / 4, 1 / 8, 1 / 8],
    ![1 / 4, 1 / 2, 1 / 8, 1 / 8],
    ![1 / 8, 1 / 8, 1 / 2, 1 / 4],
    ![1 / 8, 1 / 8, 1 / 4, 1 / 2]]

def dnaContrastSlow : Fin 4 → ℝ := ![1, 1, -1, -1]
def dnaContrastFast : Fin 4 → ℝ := ![1, -1, 1, -1]

def dnaMean (f : Fin 4 → ℝ) : ℝ := (∑ a, f a) / 4
def dnaOneVariance (f : Fin 4 → ℝ) : ℝ :=
  (∑ a, (f a - dnaMean f) ^ 2) / 4
def dnaTwoVariance (f : Fin 4 → ℝ) : ℝ :=
  ∑ a, ∑ b, (1 / 4 : ℝ) * dnaTransition a b *
    ((f a + f b) / 2 - dnaMean f) ^ 2
def dnaIndicator (a : Fin 4) (b : Fin 4) : ℝ := if a = b then 1 else 0

end
end WeightedMaxZ
-- END SHARED DEFINITIONS

namespace WeightedMaxZChallenge

open WeightedMaxZ
open scoped BigOperators
noncomputable section

variable {I K A : Type*} [Fintype I] [Fintype K] [Fintype A]
  [DecidableEq A] [DecidableEq K]

theorem pair_covariance_spectral (B : SpectralBasis A K) (rate : K → ℝ)
    (t : ℝ) (f g : A → ℝ) :
    pairCovariance B rate t f g =
      ∑ k, coefficient B f k * coefficient B g k * Real.exp (-(rate k * t)) := by
  sorry

theorem iid_covariance_spectral (B : SpectralBasis A K) (f g : A → ℝ) :
    iidCovariance B f g = ∑ k, coefficient B f k * coefficient B g k := by
  sorry

theorem raw_covariance_spectral (B : SpectralBasis A K) (rate : K → ℝ)
    (w : I → ℝ) (d : I → I → ℝ) (f g : A → ℝ) :
    rawCovariance B rate w d f g =
      ∑ k, coefficient B f k * coefficient B g k * factor w d (rate k) := by
  sorry

theorem mode_variances (B : SpectralBasis A K) (rate : K → ℝ)
    (w : I → ℝ) (d : I → I → ℝ) (k : K) :
    iidCovariance B (B.phi k) (B.phi k) = 1 ∧
    rawCovariance B rate w d (B.phi k) (B.phi k) = factor w d (rate k) := by
  sorry

theorem scalar_at_iff (B : SpectralBasis A K) (rate : K → ℝ)
    (w : I → ℝ) (d : I → I → ℝ) (γ : ℝ) :
    (∀ f : A → ℝ, rawCovariance B rate w d f f = γ * iidCovariance B f f) ↔
      ∀ k, factor w d (rate k) = γ := by
  sorry

theorem factor_antitone (w : I → ℝ) (d : I → I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i j, 0 ≤ d i j) : Antitone (factor w d) := by
  sorry

theorem factor_strictAnti (w : I → ℝ) (d : I → I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i j, 0 ≤ d i j)
    (hsep : separatedSupport w d) : StrictAnti (factor w d) := by
  sorry

theorem factor_clones (w : I → ℝ) (d : I → I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hc : cloneSupport w d) (r : ℝ) :
    factor w d r = (∑ i, w i) ^ 2 := by
  sorry

theorem scalar_calibration_iff [Nonempty K] (B : SpectralBasis A K)
    (rate : K → ℝ) (w : I → ℝ) (d : I → I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i j, 0 ≤ d i j) :
    (∃ γ : ℝ, ∀ f : A → ℝ,
      rawCovariance B rate w d f f = γ * iidCovariance B f f) ↔
    ((∀ k l, rate k = rate l) ∨ cloneSupport w d) := by
  sorry

theorem factor_pos (w : I → ℝ) (d : I → I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hi : ∃ i, 0 < w i) (r : ℝ) : 0 < factor w d r := by
  sorry

theorem generator_equal_input_iff (B : SpectralBasis A K) (rate : K → ℝ) (ρ : ℝ) :
    (∀ a b, spectralGenerator B rate a b = equalInputGenerator B ρ a b) ↔
      ∀ k, rate k = ρ := by
  sorry

theorem raw_spectral_envelope (B : SpectralBasis A K) (rate : K → ℝ)
    (w : I → ℝ) (d : I → I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ i j, 0 ≤ d i j) (kmin kmax : K)
    (hmin : ∀ k, rate kmin ≤ rate k) (hmax : ∀ k, rate k ≤ rate kmax)
    (f : A → ℝ) :
    factor w d (rate kmax) * iidCovariance B f f ≤ rawCovariance B rate w d f f ∧
    rawCovariance B rate w d f f ≤ factor w d (rate kmin) * iidCovariance B f f := by
  sorry

theorem fixed_rows_iff {R : Type*} [Nonempty R] (F : K → ℝ) (c : R → K → ℝ)
    (hpos : ∀ a, 0 < baseVariance (c a)) :
    (∃ γ : ℝ, ∀ a, modalVariance F (c a) = γ * baseVariance (c a)) ↔
    (∀ a b, modalVariance F (c a) * baseVariance (c b) =
      modalVariance F (c b) * baseVariance (c a)) := by
  sorry

theorem tree_eval_correct (r : ℝ) (T : WTree) :
    (treeEval r T).1 = evaluate r (leafTerms T) ∧
    (treeEval r T).2 = evaluate r (pairTerms T) := by
  sorry

theorem pair_terms_length (T : WTree) : (pairTerms T).length = (leafCount T) ^ 2 := by
  sorry

theorem tree_eval_work (T : WTree) : evalWork T + 13 = 14 * leafCount T := by
  sorry

theorem dna_transition_valid :
    (∀ a b, 0 < dnaTransition a b) ∧
    (∀ a, ∑ b, dnaTransition a b = 1) ∧
    (∀ a b, dnaTransition a b = dnaTransition b a) := by
  sorry

theorem dna_distinct_variance_factors :
    dnaOneVariance dnaContrastSlow = 1 ∧
    dnaOneVariance dnaContrastFast = 1 ∧
    dnaTwoVariance dnaContrastSlow = 3 / 4 ∧
    dnaTwoVariance dnaContrastFast = 5 / 8 := by
  sorry

theorem dna_no_all_score_scalar :
    ¬∃ γ : ℝ, ∀ f : Fin 4 → ℝ, dnaTwoVariance f = γ * dnaOneVariance f := by
  sorry

theorem dna_indicators_share_scalar (a : Fin 4) :
    dnaOneVariance (dnaIndicator a) = 3 / 16 ∧
    dnaTwoVariance (dnaIndicator a) = 1 / 8 ∧
    dnaTwoVariance (dnaIndicator a) = (2 / 3 : ℝ) * dnaOneVariance (dnaIndicator a) := by
  sorry

end
end WeightedMaxZChallenge
