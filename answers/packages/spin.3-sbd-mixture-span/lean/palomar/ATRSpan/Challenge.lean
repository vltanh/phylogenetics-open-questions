import Mathlib

/-! Independent ATR Challenge: intentional holes only in target declarations. -/
noncomputable section
open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
namespace SBDSpan
abbrev Tensor (ι κ : Type*) := (ι → κ) → ℝ

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def mass (p : Tensor ι κ) : ℝ := ∑ x, p x

def marginal (p : Tensor ι κ) (i : ι) (a : κ) : ℝ :=
  ∑ x, if x i = a then p x else 0

def productLaw (v : ι → κ → ℝ) : Tensor ι κ := fun x => ∏ i, v i (x i)

def base (π : κ → ℝ) : Tensor ι κ := productLaw (fun _ => π)

def centeredMonomial (π : κ → ℝ) (v : ι → κ → ℝ) (S : Finset ι) : Tensor ι κ :=
  fun y => ∏ i, if i ∈ S then v i (y i) else π (y i)

def centeredInteraction (π : κ → ℝ) (p : Tensor ι κ) (S : Finset ι) : Tensor ι κ :=
  fun y => ∑ x, p x * centeredMonomial π (fun i a => (if x i = a then 1 else 0) - π a) S y

def star (π : κ → ℝ) (M : ι → κ → κ → ℝ) : Tensor ι κ :=
  fun x => ∑ r, π r * ∏ i, M i r (x i)

def PositiveStationary (π : κ → ℝ) (M : ι → κ → κ → ℝ) : Prop :=
  (∀ i r a, 0 < M i r a) ∧
  (∀ i r, ∑ a, M i r a = 1) ∧
  (∀ i a, ∑ r, π r * M i r a = π a)

def starSet (π : κ → ℝ) : Set (Tensor ι κ) :=
  {p | ∃ M, PositiveStationary π M ∧ p = star π M}

def starSpan (π : κ → ℝ) : Submodule ℝ (Tensor ι κ) :=
  Submodule.span ℝ (starSet π)

def CommonMarginals (π : κ → ℝ) (p : Tensor ι κ) : Prop :=
  ∀ i a, marginal p i a = mass p * π a

def moment (π u : κ → ℝ) (j : ℕ) : ℝ := ∑ r, π r * u r ^ j

def perturb (π u : κ → ℝ) (v : ι → κ → ℝ) (ε : ℝ) (S : Finset ι)
    (i : ι) (r a : κ) : ℝ :=
  π a + if i ∈ S then ε * u r * v i a else 0

def AcrossMarginals (p : Tensor ι κ) : Prop :=
  ∀ i j a, marginal p i a = marginal p j a
end SBDSpan

namespace ATRSpan
section KernelDefinitions
variable {κ J : Type*} [Fintype κ] [DecidableEq κ]

abbrev Kernel (κ : Type*) := Matrix κ κ ℝ

def refresh (π : κ → ℝ) : Kernel κ := fun _ b => π b

def projection (π : κ → ℝ) (f : J → κ → ℝ) (j : J) : Kernel κ :=
  fun a b => π b * f j a * f j b

def spectralKernel (π : κ → ℝ) (f : J → κ → ℝ) (j : J) (t : ℝ) : Kernel κ :=
  refresh π + t • projection π f j

def contrastBound (f : κ → ℝ) : ℝ := 1 + ∑ a, |f a|

def kernelRadius (f : κ → ℝ) : ℝ := 1 / (2 * contrastBound f ^ 2)

def MeanZero (π : κ → ℝ) (f : J → κ → ℝ) : Prop := ∀ j, ∑ a, π a * f j a = 0

def Orthogonal (π : κ → ℝ) (f : J → κ → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∑ a, π a * f i a * f j a = 0

def Reversible (π : κ → ℝ) (M : Kernel κ) : Prop := ∀ a b, π a * M a b = π b * M b a

def Stochastic (M : Kernel κ) : Prop := ∀ a, ∑ b, M a b = 1

def Stationary (π : κ → ℝ) (M : Kernel κ) : Prop := ∀ b, ∑ a, π a * M a b = π b

end KernelDefinitions

inductive Shape where
  | leaf : Shape
  | fork : Shape → Shape → Shape
  deriving DecidableEq

namespace Shape

def Vertex : Shape → Type
  | .leaf => Unit
  | .fork l r => Unit ⊕ (Vertex l ⊕ Vertex r)

def Edge : Shape → Type
  | .leaf => PEmpty
  | .fork l r => (Unit ⊕ Edge l) ⊕ (Unit ⊕ Edge r)

def Leaf : Shape → Type
  | .leaf => Unit
  | .fork l r => Leaf l ⊕ Leaf r

instance vertexFintype : (t : Shape) → Fintype (Vertex t)
  | .leaf => inferInstanceAs (Fintype Unit)
  | .fork l r => by
    letI := vertexFintype l
    letI := vertexFintype r
    exact inferInstanceAs (Fintype (Unit ⊕ (Vertex l ⊕ Vertex r)))

instance edgeFintype : (t : Shape) → Fintype (Edge t)
  | .leaf => inferInstanceAs (Fintype PEmpty)
  | .fork l r => by
    letI := edgeFintype l
    letI := edgeFintype r
    exact inferInstanceAs (Fintype ((Unit ⊕ Edge l) ⊕ (Unit ⊕ Edge r)))

instance leafFintype : (t : Shape) → Fintype (Leaf t)
  | .leaf => inferInstanceAs (Fintype Unit)
  | .fork l r => by
    letI := leafFintype l
    letI := leafFintype r
    exact inferInstanceAs (Fintype (Leaf l ⊕ Leaf r))

instance vertexDecidableEq (t : Shape) : DecidableEq (Vertex t) := Classical.decEq _
instance edgeDecidableEq (t : Shape) : DecidableEq (Edge t) := Classical.decEq _
instance leafDecidableEq (t : Shape) : DecidableEq (Leaf t) := Classical.decEq _

def root : (t : Shape) → Vertex t
  | .leaf => ()
  | .fork _ _ => Sum.inl ()

def source : (t : Shape) → Edge t → Vertex t
  | .leaf, e => e.elim
  | .fork _ _, Sum.inl (Sum.inl _) => Sum.inl ()
  | .fork l _, Sum.inl (Sum.inr e) => Sum.inr (Sum.inl (source l e))
  | .fork _ _, Sum.inr (Sum.inl _) => Sum.inl ()
  | .fork _ r, Sum.inr (Sum.inr e) => Sum.inr (Sum.inr (source r e))

def target : (t : Shape) → Edge t → Vertex t
  | .leaf, e => e.elim
  | .fork l _, Sum.inl (Sum.inl _) => Sum.inr (Sum.inl (root l))
  | .fork l _, Sum.inl (Sum.inr e) => Sum.inr (Sum.inl (target l e))
  | .fork _ r, Sum.inr (Sum.inl _) => Sum.inr (Sum.inr (root r))
  | .fork _ r, Sum.inr (Sum.inr e) => Sum.inr (Sum.inr (target r e))

def leafVertex : (t : Shape) → Leaf t → Vertex t
  | .leaf, _ => ()
  | .fork l _, Sum.inl i => Sum.inr (Sum.inl (leafVertex l i))
  | .fork _ r, Sum.inr i => Sum.inr (Sum.inr (leafVertex r i))

end Shape

section TreeDefinitions
variable {κ J ι : Type*} [Fintype κ] [DecidableEq κ]

abbrev TreeTensor (t : Shape) (κ : Type*) := (Shape.Leaf t → κ) → ℝ

def observationMask (t : Shape) (z : Shape.Vertex t → κ) (x : Shape.Leaf t → κ) : ℝ :=
  ∏ i, if z (Shape.leafVertex t i) = x i then 1 else 0

def treeLaw (π : κ → ℝ) (t : Shape) (M : Shape.Edge t → Kernel κ) : TreeTensor t κ :=
  fun x => ∑ z : Shape.Vertex t → κ,
    (π (z (Shape.root t)) * observationMask t z x) *
      ∏ e : Shape.Edge t, M e (z (Shape.source t e)) (z (Shape.target t e))

def GoodTreeKernels (π : κ → ℝ) (t : Shape) (M : Shape.Edge t → Kernel κ) : Prop :=
  (∀ e a b, 0 < M e a b) ∧
  (∀ e, Stochastic (M e)) ∧ (∀ e, Stationary π (M e)) ∧
  (∀ e, Reversible π (M e)) ∧ (∀ e d, M e * M d = M d * M e)

def treeSet (π : κ → ℝ) (t : Shape) : Set (TreeTensor t κ) :=
  {p | ∃ M, GoodTreeKernels π t M ∧ p = treeLaw π t M}

def treeSpan (π : κ → ℝ) (t : Shape) : Submodule ℝ (TreeTensor t κ) :=
  Submodule.span ℝ (treeSet π t)

def phyloSet [Fintype ι] [DecidableEq ι] (π : κ → ℝ) : Set ((ι → κ) → ℝ) :=
  {p | ∃ (t : Shape) (labels : Shape.Leaf t ≃ ι) (M : Shape.Edge t → Kernel κ),
    GoodTreeKernels π t M ∧ p = fun x => treeLaw π t M (x ∘ labels)}

def phyloSpan [Fintype ι] [DecidableEq ι] (π : κ → ℝ) : Submodule ℝ ((ι → κ) → ℝ) :=
  Submodule.span ℝ (phyloSet π)

def choiceKernel (π : κ → ℝ) (f : J → κ → ℝ) (j : J) (b : Bool) : Kernel κ :=
  spectralKernel π f j (if b then kernelRadius (f j) else 0)

def choiceCoeff (f : J → κ → ℝ) (j : J) (b : Bool) : ℝ :=
  if b then (kernelRadius (f j))⁻¹ else -(kernelRadius (f j))⁻¹

end TreeDefinitions

section ExplicitBasisDefinitions
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def weightedSum (w : κ → ℝ) (f : κ → ℝ) : ℝ := ∑ r, w r ^ 2 * f r

def pole (w : κ → ℝ) (a r : κ) : ℝ :=
  if r = a then 1 / w a else 1 / (1 + w a)

def spike (w : κ → ℝ) (j r : κ) : ℝ := if r = j then 1 / w j else 0

def rawVector (w : κ → ℝ) (a j r : κ) : ℝ :=
  spike w j r - w j * pole w a r

def explicitBasis (π : κ → ℝ) (a : κ) (j : {j : κ // j ≠ a}) (r : κ) : ℝ :=
  rawVector (fun b => Real.sqrt (π b)) a j r

end ExplicitBasisDefinitions

section PruningDefinitions
variable {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ] [DecidableEq κ]

def leftKernels {l r : Shape} (M : Shape.Edge (.fork l r) → Kernel κ) :
    Shape.Edge l → Kernel κ := fun e => M (Sum.inl (Sum.inr e))

def rightKernels {l r : Shape} (M : Shape.Edge (.fork l r) → Kernel κ) :
    Shape.Edge r → Kernel κ := fun e => M (Sum.inr (Sum.inr e))

def leftRootKernel {l r : Shape} (M : Shape.Edge (.fork l r) → Kernel κ) : Kernel κ :=
  M (Sum.inl (Sum.inl ()))

def rightRootKernel {l r : Shape} (M : Shape.Edge (.fork l r) → Kernel κ) : Kernel κ :=
  M (Sum.inr (Sum.inl ()))

def leftPattern {l r : Shape} (x : Shape.Leaf (.fork l r) → κ) : Shape.Leaf l → κ :=
  fun i => x (Sum.inl i)

def rightPattern {l r : Shape} (x : Shape.Leaf (.fork l r) → κ) : Shape.Leaf r → κ :=
  fun i => x (Sum.inr i)

def message : (t : Shape) → (Shape.Edge t → Kernel κ) → (Shape.Leaf t → κ) → κ → ℝ
  | .leaf, _, x, a => if a = x () then 1 else 0
  | .fork l r, M, x, a =>
      (∑ b, leftRootKernel M a b * message l (leftKernels M) (leftPattern x) b) *
      (∑ b, rightRootKernel M a b * message r (rightKernels M) (rightPattern x) b)

end PruningDefinitions

section ModesDefinitions
variable {κ J : Type*} [Fintype κ] [DecidableEq κ]

def modeValue (f : J → κ → ℝ) : Option J → κ → ℝ
  | none, _ => 1
  | some j, a => f j a

def modeKernel (π : κ → ℝ) (f : J → κ → ℝ) : Option J → Kernel κ
  | none => refresh π
  | some j => projection π f j

def modeChoice (π : κ → ℝ) (f : J → κ → ℝ) (j₀ : J) : Option J → Bool → Kernel κ
  | none, _ => spectralKernel π f j₀ 0
  | some j, b => choiceKernel π f j b

def modeCoeff (f : J → κ → ℝ) : Option J → Bool → ℝ
  | none, b => if b then 0 else 1
  | some j, b => choiceCoeff f j b

def cubicMoment (π : κ → ℝ) (f : J → κ → ℝ) (i j k : Option J) : ℝ :=
  ∑ a, π a * (modeValue f i a * modeValue f j a * modeValue f k a)

def modeTensor {ι : Type*} [Fintype ι] (π : κ → ℝ) (f : J → κ → ℝ)
    (m : ι → Option J) : (ι → κ) → ℝ :=
  fun x => ∏ i, π (x i) * modeValue f (m i) (x i)

end ModesDefinitions

section CombDefinitions
variable {κ J : Type*} [Fintype κ] [DecidableEq κ]

def comb : ℕ → Shape
  | 0 => .fork .leaf .leaf
  | n+1 => .fork .leaf (comb n)

def combFirst : (n : ℕ) → Shape.Leaf (comb n)
  | 0 => Sum.inl ()
  | _+1 => Sum.inl ()

def combLastLeft : (n : ℕ) → Shape.Leaf (comb n)
  | 0 => Sum.inl ()
  | n+1 => Sum.inr (combLastLeft n)

def combLastRight : (n : ℕ) → Shape.Leaf (comb n)
  | 0 => Sum.inr ()
  | n+1 => Sum.inr (combLastRight n)

def combModes (j : J) : (n : ℕ) →
    (Shape.Leaf (comb n) → Option J) → Shape.Edge (comb n) → Option J
  | 0, m, Sum.inl (Sum.inl _) => m (Sum.inl ())
  | 0, _, Sum.inl (Sum.inr e) => e.elim
  | 0, m, Sum.inr (Sum.inl _) => m (Sum.inr ())
  | 0, _, Sum.inr (Sum.inr e) => e.elim
  | _+1, m, Sum.inl (Sum.inl _) => m (Sum.inl ())
  | _+1, _, Sum.inl (Sum.inr e) => e.elim
  | _+1, _, Sum.inr (Sum.inl _) => some j
  | n+1, m, Sum.inr (Sum.inr e) => combModes j n (fun i => m (Sum.inr i)) e

def combCoefficient (π : κ → ℝ) (f : J → κ → ℝ) (j : J) :
    (n : ℕ) → (Shape.Leaf (comb n) → Option J) → ℝ
  | 0, m => cubicMoment π f (some j) (m (Sum.inl ())) (m (Sum.inr ()))
  | n+1, m => cubicMoment π f (some j) (m (Sum.inl ())) (some j) *
      combCoefficient π f j n (fun i => m (Sum.inr i))

def squareMoment (π : κ → ℝ) (f : J → κ → ℝ) (j : J) : ℝ :=
  ∑ a, π a * (f j a * f j a)

end CombDefinitions

section TensorAssemblyDefinitions
variable {ι κ J : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J]

abbrev Tensor (ι κ : Type*) := (ι → κ) → ℝ

def pairMarginal (p : Tensor ι κ) (i j : ι) (a b : κ) : ℝ :=
  ∑ x, if x i = a ∧ x j = b then p x else 0

def PairSymmetric (p : Tensor ι κ) : Prop :=
  ∀ i j a b, pairMarginal p i j a b = pairMarginal p i j b a

def LinearConstraints (π : κ → ℝ) (p : Tensor ι κ) : Prop :=
  SBDSpan.CommonMarginals π p ∧ PairSymmetric p

def coordinateEval (r : κ) : (κ → ℝ) →ₗ[ℝ] ℝ where
  toFun v := v r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def interactionML (π : κ → ℝ) (S : Finset ι) :
    ((i : S) → (κ → ℝ)) →ₘₗ[ℝ] Tensor ι κ :=
  MultilinearMap.pi fun y =>
    (∏ i ∈ Sᶜ, π (y i)) •
      ((MultilinearMap.mkPiAlgebra ℝ S ℝ).compLinearMap
        (fun i => coordinateEval (y i)))

def basisInteraction (π : κ → ℝ) (f : J → κ → ℝ)
    (S : Finset ι) (mode : S → J) : Tensor ι κ :=
  interactionML π S (fun i b => π b * f (mode i) b)

def pairInteraction (π : κ → ℝ) (i j : ι) (u v : κ → ℝ) : Tensor ι κ :=
  interactionML π {i, j} (fun k => if (k : ι) = i then u else v)

end TensorAssemblyDefinitions

section NonsingularDefinitions
variable {κ ι : Type*} [Fintype κ] [DecidableEq κ]

def regularize (M : Kernel κ) (t : ℝ) : Kernel κ := (1-t) • M + t • (1 : Kernel κ)

def nonsingularTreeSet (π : κ → ℝ) (T : Shape) : Set (TreeTensor T κ) :=
  {p | ∃ M, GoodTreeKernels π T M ∧ (∀ e, (M e).det ≠ 0) ∧ p = treeLaw π T M}

def nonsingularTreeSpan (π : κ → ℝ) (T : Shape) : Submodule ℝ (TreeTensor T κ) :=
  Submodule.span ℝ (nonsingularTreeSet π T)

def nonsingularPhyloSet [Fintype ι] [DecidableEq ι] (π : κ → ℝ) : Set ((ι → κ) → ℝ) :=
  {p | ∃ (T : Shape) (labels : Shape.Leaf T ≃ ι) (M : Shape.Edge T → Kernel κ),
    GoodTreeKernels π T M ∧ (∀ e, (M e).det ≠ 0) ∧
      p = fun x => treeLaw π T M (x ∘ labels)}

def nonsingularPhyloSpan [Fintype ι] [DecidableEq ι] (π : κ → ℝ) :
    Submodule ℝ ((ι → κ) → ℝ) := Submodule.span ℝ (nonsingularPhyloSet π)

end NonsingularDefinitions

section SpanDefinitions
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def SignedATRMixture (π : κ → ℝ) (p : Tensor ι κ) : Prop :=
  ∃ (c : Tensor ι κ → ℝ) (t : Finset (Tensor ι κ)),
    (∀ q ∈ t, q ∈ nonsingularPhyloSet π) ∧ (∑ q ∈ t, c q) = 1 ∧
      (∑ q ∈ t, c q • q) = p

end SpanDefinitions

section VariableDefinitions
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def VariableConstraints (p : Tensor ι κ) : Prop :=
  SBDSpan.AcrossMarginals p ∧ PairSymmetric p

def variableATRSet : Set (Tensor ι κ) :=
  {p | ∃ π : κ → ℝ, (∀ a, 0 < π a) ∧ (∑ a, π a = 1) ∧
    p ∈ nonsingularPhyloSet π}

def variableATRSpan : Submodule ℝ (Tensor ι κ) :=
  Submodule.span ℝ (variableATRSet (ι := ι) (κ := κ))

def SignedVariableATRMixture (p : Tensor ι κ) : Prop :=
  ∃ (c : Tensor ι κ → ℝ) (t : Finset (Tensor ι κ)),
    (∀ q ∈ t, q ∈ variableATRSet) ∧ (∑ q ∈ t, c q) = 1 ∧
      (∑ q ∈ t, c q • q) = p

end VariableDefinitions

end ATRSpan
-- END SHARED DEFINITIONS

namespace ATRSpanChallenge
open ATRSpan
variable {ι κ J : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J]

/-- Theorem 7, nonsingular ATR linear span. -/
theorem mem_nonsingularPhyloSpan_iff [Nonempty ι] (π : κ → ℝ)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1) (hk : 3 ≤ Fintype.card κ)
    (p : Tensor ι κ) :
    p ∈ nonsingularPhyloSpan π ↔ LinearConstraints π p := by
  sorry

/-- Theorem 7, signed affine hull. -/
theorem signedATRMixture_iff [Nonempty ι] (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (hk : 3 ≤ Fintype.card κ) (p : Tensor ι κ) :
    SignedATRMixture π p ↔ SBDSpan.mass p = 1 ∧ LinearConstraints π p := by
  sorry

/-- Theorem 7, complete linear invariants. -/
theorem linear_rule_complete [Nonempty ι] (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (hk : 3 ≤ Fintype.card κ)
    (L : Tensor ι κ →ₗ[ℝ] ℝ) :
    (∀ p ∈ nonsingularPhyloSet π, L p = 0) ↔
      (∀ p, LinearConstraints π p → L p = 0) := by
  sorry

/-- Theorem 7, actual-tree necessity. -/
theorem treeLaw_linearConstraints (π : κ → ℝ) (hs : ∑ a, π a = 1) (t : Shape)
    (M : Shape.Edge t → Kernel κ) (hM : GoodTreeKernels π t M) :
    LinearConstraints π (treeLaw π t M) := by
  sorry

/-- Lemma 8, centered basis. -/
theorem explicitBasis_mean (π : κ → ℝ) (hπ : ∀ r, 0 < π r)
    (hs : ∑ r, π r = 1) (a : κ) (j : {j : κ // j ≠ a}) :
    (∑ r, π r * explicitBasis π a j r) = 0 := by
  sorry

/-- Lemma 8, orthonormality. -/
theorem explicitBasis_orthogonal (π : κ → ℝ) (hπ : ∀ r, 0 < π r)
    (hs : ∑ r, π r = 1) (a : κ) (i j : {j : κ // j ≠ a}) :
    (∑ r, π r * (explicitBasis π a i r * explicitBasis π a j r)) =
      if i = j then 1 else 0 := by
  sorry

/-- Lemma 8, coordinate completeness. -/
theorem explicitBasis_complete (π : κ → ℝ) (hπ : ∀ r, 0 < π r)
    (hs : ∑ r, π r = 1) (a r s : κ) :
    π s * (1 + ∑ j : {j : κ // j ≠ a}, explicitBasis π a j r * explicitBasis π a j s) =
      if r = s then 1 else 0 := by
  sorry

/-- Lemma 8, all cubic moments nonzero. -/
theorem explicitBasis_third_ne_zero (π : κ → ℝ) (hπ : ∀ r, 0 < π r)
    (hs : ∑ r, π r = 1) (hc : 3 ≤ Fintype.card κ) (a : κ)
    (hmax : ∀ r, π r ≤ π a) (i j k : {j : κ // j ≠ a}) :
    (∑ r, π r * (explicitBasis π a i r * explicitBasis π a j r * explicitBasis π a k r)) ≠ 0 := by
  sorry

/-- Lemma 8, unconditional good basis. -/
theorem exists_explicit_good_basis (π : κ → ℝ) (hπ : ∀ r, 0 < π r)
    (hs : ∑ r, π r = 1) (hc : 3 ≤ Fintype.card κ) :
    ∃ a : κ,
      (∀ j : {j : κ // j ≠ a}, ∑ r, π r * explicitBasis π a j r = 0) ∧
      (∀ i j : {j : κ // j ≠ a},
        (∑ r, π r * (explicitBasis π a i r * explicitBasis π a j r)) =
          if i = j then 1 else 0) ∧
      (∀ r s : κ,
        π s * (1 + ∑ j : {j : κ // j ≠ a}, explicitBasis π a j r * explicitBasis π a j s) =
          if r = s then 1 else 0) ∧
      (∀ i j k : {j : κ // j ≠ a},
        (∑ r, π r * (explicitBasis π a i r * explicitBasis π a j r * explicitBasis π a k r)) ≠ 0) := by
  sorry

/-- Lemma 9, positive commuting witnesses. -/
theorem modeChoice_good (π : κ → ℝ) (f : J → κ → ℝ) (j₀ : J)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1)
    (hm : MeanZero π f) (ho : Orthogonal π f) (t : Shape)
    (mode : Shape.Edge t → Option J) (b : Shape.Edge t → Bool) :
    GoodTreeKernels π t (fun e => modeChoice π f j₀ (mode e) (b e)) := by
  sorry

/-- Lemma 9, exact tree finite differences. -/
theorem tree_mode_expansion (π : κ → ℝ) (f : J → κ → ℝ) (j₀ : J)
    (t : Shape) (mode : Shape.Edge t → Option J) :
    treeLaw π t (fun e => modeKernel π f (mode e)) =
      ∑ b : Shape.Edge t → Bool,
        (∏ e, modeCoeff f (mode e) (b e)) •
          treeLaw π t (fun e => modeChoice π f j₀ (mode e) (b e)) := by
  sorry

/-- Lemma 9, exact comb contraction. -/
theorem comb_law (π : κ → ℝ) (f : J → κ → ℝ) (j : J) (n : ℕ)
    (m : Shape.Leaf (comb (n+1)) → Option J)
    (hfirst : m (combFirst (n+1)) = some j) :
    treeLaw π (comb (n+1)) (fun e => modeKernel π f (combModes j (n+1) m e)) =
      (squareMoment π f j *
        combCoefficient π f j n (fun i => m (Sum.inr i))) • modeTensor π f m := by
  sorry

/-- Lemma 9, all higher interactions. -/
theorem highInteraction_mem (π : κ → ℝ) (f : J → κ → ℝ)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1)
    (hm : MeanZero π f) (ho : Orthogonal π f)
    (hq : ∀ j, squareMoment π f j ≠ 0)
    (hc : ∀ i j k, cubicMoment π f (some i) (some j) (some k) ≠ 0)
    (S : Finset ι) (hS : 3 ≤ S.card) (mode : S → J) :
    basisInteraction π f S mode ∈ phyloSpan π := by
  sorry

/-- Lemma 9, symmetric pair squares. -/
theorem pair_square_mem (π : κ → ℝ) (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1)
    (i j : ι) (hij : i ≠ j) (u : κ → ℝ) (hu : ∑ a, u a = 0) :
    pairInteraction π i j u u ∈ phyloSpan π := by
  sorry

/-- Lemma 10, removal of all singular parameters. -/
theorem nonsingularPhyloSpan_eq [Fintype ι] [DecidableEq ι] (π : κ → ℝ) :
    nonsingularPhyloSpan (ι := ι) π = phyloSpan π := by
  sorry

/-- Theorem 11, varying-composition ATR linear span. -/
theorem mem_variableATRSpan_iff [Nonempty ι] (hk : 3 ≤ Fintype.card κ)
    (p : Tensor ι κ) :
    p ∈ variableATRSpan ↔ VariableConstraints p := by
  sorry

/-- Theorem 11, signed affine hull. -/
theorem signedVariableATRMixture_iff [Nonempty ι] (hk : 3 ≤ Fintype.card κ)
    (p : Tensor ι κ) :
    SignedVariableATRMixture p ↔ SBDSpan.mass p = 1 ∧ VariableConstraints p := by
  sorry

/-- Theorem 11, complete linear invariants. -/
theorem variable_linear_rule_complete [Nonempty ι] (hk : 3 ≤ Fintype.card κ)
    (L : Tensor ι κ →ₗ[ℝ] ℝ) :
    (∀ p ∈ variableATRSet, L p = 0) ↔ (∀ p, VariableConstraints p → L p = 0) := by
  sorry

end ATRSpanChallenge
