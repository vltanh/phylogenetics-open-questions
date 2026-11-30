module

public import Mathlib

@[expose] public section

noncomputable section

namespace ThreeBlob

/-- Rooted leaf-labelled binary trees. Equality here is stronger than unrooted equality. -/
inductive Tree (α : Type*) where
  | tip : α → Tree α
  | fork : Tree α → Tree α → Tree α
  deriving DecidableEq, Repr

/-- A displayed tree before suppressing vertices of indegree and outdegree one. -/
inductive RawTree (V α : Type*) where
  | tip : V → α → RawTree V α
  | unary : V → RawTree V α → RawTree V α
  | fork : V → RawTree V α → RawTree V α → RawTree V α
  deriving DecidableEq, Repr

def RawTree.root {V α : Type*} : RawTree V α → V
  | .tip v _ => v
  | .unary v _ => v
  | .fork v _ _ => v

def RawTree.reduce {V α : Type*} : RawTree V α → Tree α
  | .tip _ a => .tip a
  | .unary _ t => t.reduce
  | .fork _ a b => .fork a.reduce b.reduce

def RawTree.edgeList {V α : Type*} : RawTree V α → List (V × V)
  | .tip _ _ => []
  | .unary v t => (v, t.root) :: t.edgeList
  | .fork v a b => (v, a.root) :: (v, b.root) :: (a.edgeList ++ b.edgeList)

def RawTree.edges {V α : Type*} [DecidableEq V] (t : RawTree V α) : Finset (V × V) :=
  t.edgeList.toFinset

def Tree.graft {α β : Type*} (f : α → Tree β) : Tree α → Tree β
  | .tip a => f a
  | .fork a b => .fork (a.graft f) (b.graft f)

abbrev Vertex := Fin 13
abbrev Sample := Fin 6

def blockA : RawTree Vertex Sample := .fork 4 (.tip 7 0) (.tip 8 1)
def blockB : RawTree Vertex Sample := .fork 5 (.tip 9 2) (.tip 10 3)
def blockC : RawTree Vertex Sample := .fork 6 (.tip 11 4) (.tip 12 5)

/-- Vertices 1,2,3 form the triangle. Vertex 3 is its hybrid. Root 0 is outside. -/
def networkEdges : Finset (Vertex × Vertex) :=
  {(0,1), (0,6), (1,2), (1,3), (2,3), (2,5), (3,4),
   (4,7), (4,8), (5,9), (5,10), (6,11), (6,12)}

def switchingEdges (z : Bool) : Finset (Vertex × Vertex) :=
  networkEdges.erase (if z then (1,3) else (2,3))

/-- Actual rooted trees obtained by retaining respectively the upper/lower parent of 3. -/
def switchingTree : Bool → RawTree Vertex Sample
  | false => .fork 0 (.fork 1 (.unary 3 blockA) (.unary 2 blockB)) blockC
  | true => .fork 0 (.unary 1 (.fork 2 (.unary 3 blockA) blockB)) blockC

def contractedTree : RawTree Vertex Sample :=
  .fork 0 (.fork 1 blockA blockB) blockC

def commonTree : Tree Sample := contractedTree.reduce

def inDegree (E : Finset (Vertex × Vertex)) (v : Vertex) : ℕ :=
  (E.filter (fun e => e.2 = v)).card

def outDegree (E : Finset (Vertex × Vertex)) (v : Vertex) : ℕ :=
  (E.filter (fun e => e.1 = v)).card

/-- A finite degree/topological-order certificate for the displayed counterexample network. -/
def BinaryDAGCertificate : Prop :=
  (∀ e ∈ networkEdges, e.1.val < e.2.val) ∧
  inDegree networkEdges 0 = 0 ∧ outDegree networkEdges 0 = 2 ∧
  inDegree networkEdges 3 = 2 ∧ outDegree networkEdges 3 = 1 ∧
  (∀ v : Vertex, 7 ≤ v.val → inDegree networkEdges v = 1 ∧ outDegree networkEdges v = 0) ∧
  (∀ v : Vertex, v ≠ 0 → v ≠ 3 → v.val < 7 →
    inDegree networkEdges v = 1 ∧ outDegree networkEdges v = 2)

def crossing (S : Finset Vertex) : Finset (Vertex × Vertex) :=
  networkEdges.filter (fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))

/-- The triangle has exactly three incident cut edges, with explicit sides witnessing each cut. -/
def ThreeBlobCertificate : Prop :=
  (1,2) ∈ networkEdges ∧ (1,3) ∈ networkEdges ∧ (2,3) ∈ networkEdges ∧
  crossing {1,2,3} = {(0,1), (2,5), (3,4)} ∧
  crossing {0,6,11,12} = {(0,1)} ∧
  crossing {5,9,10} = {(2,5)} ∧
  crossing {4,7,8} = {(3,4)}

/-- The two-state mean. State true has probability g. -/
def twoMean (g x₀ x₁ : ℝ) : ℝ := (1 - g) * x₀ + g * x₁

def twoCov (g x₀ x₁ y₀ y₁ : ℝ) : ℝ :=
  twoMean g (x₀ * y₀) (x₁ * y₁) - twoMean g x₀ x₁ * twoMean g y₀ y₁

def atomLaw {α : Type*} [DecidableEq α] (t : Tree α) : Tree α → ℝ :=
  fun u => if u = t then 1 else 0

def triangleLaw {α : Type*} [DecidableEq α] (g : ℝ) (f : Sample → Tree α) : Tree α → ℝ :=
  fun u => twoMean g
    (atomLaw ((switchingTree false).reduce.graft f) u)
    (atomLaw ((switchingTree true).reduce.graft f) u)

def mixture {ι α : Type*} [Fintype ι] (w : ι → ℝ)
    (P : ι → Tree α → ℝ) : Tree α → ℝ := fun t => ∑ i, w i * P i t

abbrev Port := Fin 3
abbrev PortCut := Finset (Finset Port)

def portCut (S : Finset Port) : PortCut := {S, Finset.univ \ S}

def tripodCuts : Finset PortCut := Finset.univ.image (fun i : Port => portCut {i})

def ProperLocalCuts (C : Finset PortCut) : Prop :=
  ∀ s ∈ C, ∃ S : Finset Port, S.Nonempty ∧ S ≠ Finset.univ ∧ s = portCut S

/-- Recovered arm lengths of a three-leaf metric tree. -/
def tripodArms (dAB dAC dBC : ℝ) : ℝ × ℝ × ℝ :=
  ((dAB + dAC - dBC) / 2, (dAB + dBC - dAC) / 2, (dAC + dBC - dAB) / 2)

/-- The two non-hybrid arms exchange the positive tree-edge segment t. -/
def metricCov (g a b t : ℝ) : ℝ := twoCov g a (a + t) (b + t) b

def mean {ι : Type*} [Fintype ι] (w x : ι → ℝ) : ℝ := ∑ i, w i * x i

def covariance {ι : Type*} [Fintype ι] (w x y : ι → ℝ) : ℝ :=
  mean w (fun i => x i * y i) - mean w x * mean w y

/-- Noise is sampled first; the common inheritance choice is independent of that noise.
The two noise coordinates may be correlated with one another. -/
def decoratedCov {ι : Type*} [Fintype ι] (w x y : ι → ℝ) (g t : ℝ) : ℝ :=
  mean w (fun i => twoMean g (x i * (y i + t)) ((x i + t) * y i)) -
  mean w (fun i => twoMean g (x i) (x i + t)) *
  mean w (fun i => twoMean g (y i + t) (y i))

def productWeight {ι κ : Type*} (w : ι → ℝ) (v : κ → ℝ) : ι × κ → ℝ :=
  fun p => w p.1 * v p.2

/-- A covariance polynomial for a finite switching model. -/
def covariancePoly {ι σ : Type*} [Fintype ι]
    (w x y : ι → MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  (∑ i, w i * (x i * y i)) - (∑ i, w i * x i) * (∑ i, w i * y i)

/-- One independent parental choice at each hybrid. No bound is placed on the level. -/
def switchingWeightPoly {H E : Type*} [Fintype H] (s : H → Bool) :
    MvPolynomial (H ⊕ E) ℝ :=
  ∏ h, if s h then MvPolynomial.X (Sum.inl h) else 1 - MvPolynomial.X (Sum.inl h)

/-- On any fixed switching, an arm length is a fixed linear combination of original edge lengths.
For an actual reduced metric tripod these coefficients come from its path incidences. -/
def armPoly {H E : Type*} [Fintype E] (c : (H → Bool) → E → ℝ) (s : H → Bool) :
    MvPolynomial (H ⊕ E) ℝ :=
  ∑ e, MvPolynomial.C (c s e) * MvPolynomial.X (Sum.inr e)

def switchingWeight {H : Type*} [Fintype H] (g : H → ℝ) (s : H → Bool) : ℝ :=
  ∏ h, if s h then g h else 1-g h

def armLength {H E : Type*} [Fintype E] (c : (H → Bool) → E → ℝ)
    (l : E → ℝ) (s : H → Bool) : ℝ := ∑ e, c s e * l e

def switchingCovariancePoly {H E : Type*} [Fintype H] [DecidableEq H] [Fintype E]
    (cA cB : (H → Bool) → E → ℝ) : MvPolynomial (H ⊕ E) ℝ :=
  covariancePoly switchingWeightPoly (armPoly cA) (armPoly cB)

end ThreeBlob

namespace ThreeBlobChallenge

open ThreeBlob

theorem concrete_binary_network : BinaryDAGCertificate := by
  sorry

theorem concrete_three_blob : ThreeBlobCertificate := by
  sorry

theorem actual_switching_edges (z : Bool) :
    (switchingTree z).edges = switchingEdges z := by
  sorry

theorem switching_reduction (z : Bool) : (switchingTree z).reduce = commonTree := by
  sorry

theorem triangle_law_eq_atom {α : Type*} [DecidableEq α] (g : ℝ)
    (f : Sample → ThreeBlob.Tree α) : triangleLaw g f = atomLaw (commonTree.graft f) := by
  sorry

theorem mixture_contraction {ι α : Type*} [Fintype ι] [DecidableEq α]
    (w : ι → ℝ) (g : ι → ℝ) (f : ι → Sample → ThreeBlob.Tree α) :
    mixture w (fun i => triangleLaw (g i) (f i)) =
      mixture w (fun i => atomLaw (commonTree.graft (f i))) := by
  sorry

theorem no_topological_detector {α : Type*} [DecidableEq α] (g : ℝ)
    (f : Sample → ThreeBlob.Tree α) :
    ¬ ∃ detector : (ThreeBlob.Tree α → ℝ) → Bool,
      detector (atomLaw (commonTree.graft f)) = false ∧
      detector (triangleLaw g f) = true := by
  sorry

theorem three_port_cut_absorption (C : Finset PortCut) (hC : ProperLocalCuts C) :
    tripodCuts ∪ C = tripodCuts := by
  sorry

theorem tripod_arm_recovery (a b c : ℝ) :
    tripodArms (a + b) (a + c) (b + c) = (a,b,c) := by
  sorry

theorem metric_covariance_formula (g a b t : ℝ) :
    metricCov g a b t = -(g * (1-g) * t^2) := by
  sorry

theorem metric_covariance_negative (g a b t : ℝ) (hg₀ : 0 < g)
    (hg₁ : g < 1) (ht : 0 < t) : metricCov g a b t < 0 := by
  sorry

theorem metric_covariance_zero_iff (g a b t : ℝ) :
    metricCov g a b t = 0 ↔ g = 0 ∨ g = 1 ∨ t = 0 := by
  sorry

theorem decorated_covariance_formula {ι : Type*} [Fintype ι] (w x y : ι → ℝ)
    (hw : ∑ i, w i = 1) (g t : ℝ) :
    decoratedCov w x y g t = covariance w x y - g * (1-g) * t^2 := by
  sorry

theorem decorated_independent_covariance {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (v : κ → ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1) (g t : ℝ) :
    decoratedCov (productWeight w v) (fun p => x p.1) (fun p => y p.2) g t =
      -(g * (1-g) * t^2) := by
  sorry

theorem decorated_covariance_negative_iff {ι : Type*} [Fintype ι]
    (w x y : ι → ℝ) (hw : ∑ i, w i = 1) (g t : ℝ) :
    decoratedCov w x y g t < 0 ↔ covariance w x y < g * (1-g) * t^2 := by
  sorry

theorem switching_covariance_polynomial {H E : Type*} [Fintype H] [DecidableEq H] [Fintype E]
    (cA cB : (H → Bool) → E → ℝ) (g : H → ℝ) (l : E → ℝ) :
    MvPolynomial.eval (Sum.elim g l) (switchingCovariancePoly cA cB) =
      covariance (switchingWeight g) (armLength cA l) (armLength cB l) := by
  sorry

theorem polynomial_exception_proper {σ : Type*} (P : Fin 3 → MvPolynomial σ ℝ)
    (i : Fin 3) (a : σ → ℝ) (g t : ℝ) (hg₀ : 0 < g) (hg₁ : g < 1) (ht : 0 < t)
    (hw : MvPolynomial.eval a (P i) = -(g * (1-g) * t^2)) :
    P i ≠ 0 ∧ ∃ b : σ → ℝ, ¬ ∀ j : Fin 3, MvPolynomial.eval b (P j) = 0 := by
  sorry

end ThreeBlobChallenge
