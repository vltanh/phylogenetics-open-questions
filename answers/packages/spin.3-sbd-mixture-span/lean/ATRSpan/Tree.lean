import ATRSpan.Kernel

/-! Finite rooted binary trees and their actual latent-state parametrization.
The root has degree two; suppressing it gives an unrooted phylogenetic tree.
All sums range over actual assignments of states to vertices. -/
noncomputable section
open scoped BigOperators
namespace ATRSpan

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

/-- Every nonroot vertex is the target of exactly one edge. -/
theorem root_edge_product (t : Shape) {κ : Type*} (π : κ → ℝ)
    (z : Vertex t → κ) :
    π (z (root t)) * ∏ e : Edge t, π (z (target t e)) =
      ∏ v : Vertex t, π (z v) := by
  induction t with
  | leaf =>
    change π (z ()) * (∏ e : PEmpty, π (z e.elim)) = ∏ v : Unit, π (z v)
    simp
  | fork l r hl hr =>
    have hleft := hl (fun v => z (Sum.inr (Sum.inl v)))
    have hright := hr (fun v => z (Sum.inr (Sum.inr v)))
    change π (z (Sum.inl ())) * (∏ e : (Unit ⊕ Edge l) ⊕ (Unit ⊕ Edge r),
      π (z (target (.fork l r) e))) =
      ∏ v : Unit ⊕ (Vertex l ⊕ Vertex r), π (z v)
    simp only [Fintype.prod_sum_type, Fintype.prod_unique, target]
    rw [← hleft, ← hright]

end Shape

variable {κ J ι : Type*} [Fintype κ] [DecidableEq κ]

abbrev TreeTensor (t : Shape) (κ : Type*) := (Shape.Leaf t → κ) → ℝ

def observationMask (t : Shape) (z : Shape.Vertex t → κ) (x : Shape.Leaf t → κ) : ℝ :=
  ∏ i, if z (Shape.leafVertex t i) = x i then 1 else 0

/-- The ordinary finite Markov-tree likelihood, with leaf assignments imposed by indicators. -/
def treeLaw (π : κ → ℝ) (t : Shape) (M : Shape.Edge t → Kernel κ) : TreeTensor t κ :=
  fun x => ∑ z : Shape.Vertex t → κ,
    (π (z (Shape.root t)) * observationMask t z x) *
      ∏ e : Shape.Edge t, M e (z (Shape.source t e)) (z (Shape.target t e))

def kernelEntry (a b : κ) : Kernel κ →ₗ[ℝ] ℝ where
  toFun M := M a b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Multilinearity is built from entry evaluation and an actual product over tree edges. -/
def treeLawML (π : κ → ℝ) (t : Shape) :
    ((e : Shape.Edge t) → Kernel κ) →ₘₗ[ℝ] TreeTensor t κ :=
  MultilinearMap.pi fun x =>
    ∑ z : Shape.Vertex t → κ,
      (π (z (Shape.root t)) * observationMask t z x) •
        ((MultilinearMap.mkPiAlgebra ℝ (Shape.Edge t) ℝ).compLinearMap
          (fun e => kernelEntry (z (Shape.source t e)) (z (Shape.target t e))))

theorem treeLawML_apply (π : κ → ℝ) (t : Shape) (M : Shape.Edge t → Kernel κ) :
    treeLawML π t M = treeLaw π t M := by
  ext x
  simp [treeLawML, treeLaw, kernelEntry, MultilinearMap.pi_apply,
    MultilinearMap.compLinearMap_apply] <;> rfl

def GoodTreeKernels (π : κ → ℝ) (t : Shape) (M : Shape.Edge t → Kernel κ) : Prop :=
  (∀ e a b, 0 < M e a b) ∧
  (∀ e, Stochastic (M e)) ∧ (∀ e, Stationary π (M e)) ∧
  (∀ e, Reversible π (M e)) ∧ (∀ e d, M e * M d = M d * M e)

def treeSet (π : κ → ℝ) (t : Shape) : Set (TreeTensor t κ) :=
  {p | ∃ M, GoodTreeKernels π t M ∧ p = treeLaw π t M}

def treeSpan (π : κ → ℝ) (t : Shape) : Submodule ℝ (TreeTensor t κ) :=
  Submodule.span ℝ (treeSet π t)

/-- All labelled binary tree topologies; the shape provides the actual finite graph. -/
def phyloSet [Fintype ι] [DecidableEq ι] (π : κ → ℝ) : Set ((ι → κ) → ℝ) :=
  {p | ∃ (t : Shape) (labels : Shape.Leaf t ≃ ι) (M : Shape.Edge t → Kernel κ),
    GoodTreeKernels π t M ∧ p = fun x => treeLaw π t M (x ∘ labels)}

def phyloSpan [Fintype ι] [DecidableEq ι] (π : κ → ℝ) : Submodule ℝ ((ι → κ) → ℝ) :=
  Submodule.span ℝ (phyloSet π)

def choiceKernel (π : κ → ℝ) (f : J → κ → ℝ) (j : J) (b : Bool) : Kernel κ :=
  spectralKernel π f j (if b then kernelRadius (f j) else 0)

def choiceCoeff (f : J → κ → ℝ) (j : J) (b : Bool) : ℝ :=
  if b then (kernelRadius (f j))⁻¹ else -(kernelRadius (f j))⁻¹

theorem projection_as_choices (π : κ → ℝ) (f : J → κ → ℝ) (j : J) :
    projection π f j = ∑ b : Bool, choiceCoeff f j b • choiceKernel π f j b := by
  have he : kernelRadius (f j) ≠ 0 := ne_of_gt (kernelRadius_pos (f j))
  ext a b
  simp only [Fintype.sum_bool, choiceCoeff, choiceKernel, Bool.false_eq_true, if_false,
    if_true, spectralKernel, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_apply]
  field_simp [he]
  ring

theorem choiceKernel_good (π : κ → ℝ) (f : J → κ → ℝ)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1)
    (hm : MeanZero π f) (ho : Orthogonal π f) (t : Shape)
    (mode : Shape.Edge t → J) (b : Shape.Edge t → Bool) :
    GoodTreeKernels π t (fun e => choiceKernel π f (mode e) (b e)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e a c
    cases hb : b e
    · simpa [choiceKernel, hb, spectralKernel_zero] using refresh_positive π hπ a c
    · simpa [choiceKernel, hb] using spectralKernel_positive π f hπ (mode e) a c
  · intro e
    exact spectralKernel_stochastic π f hs hm _ _
  · intro e
    exact spectralKernel_stationary π f hs hm _ _
  · intro e
    exact spectralKernel_reversible π f _ _
  · intro e d
    exact spectralKernel_commute π f hm ho _ _ _ _

/-- Exact edgewise finite differences of positive commuting kernels. -/
theorem tree_projection_expansion (π : κ → ℝ) (f : J → κ → ℝ)
    (t : Shape) (mode : Shape.Edge t → J) :
    treeLaw π t (fun e => projection π f (mode e)) =
      ∑ b : Shape.Edge t → Bool,
        (∏ e, choiceCoeff f (mode e) (b e)) •
          treeLaw π t (fun e => choiceKernel π f (mode e) (b e)) := by
  simp_rw [← treeLawML_apply]
  have hm : (fun e => projection π f (mode e)) =
      fun e => ∑ b : Bool, choiceCoeff f (mode e) b • choiceKernel π f (mode e) b :=
    funext fun e => projection_as_choices π f (mode e)
  rw [hm]
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro b _
  exact MultilinearMap.map_smul_univ _ _ _

theorem tree_projection_mem (π : κ → ℝ) (f : J → κ → ℝ)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1)
    (hm : MeanZero π f) (ho : Orthogonal π f) (t : Shape)
    (mode : Shape.Edge t → J) :
    treeLaw π t (fun e => projection π f (mode e)) ∈ treeSpan π t := by
  rw [tree_projection_expansion]
  apply Submodule.sum_mem
  intro b _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨_, choiceKernel_good π f hπ hs hm ho t mode b, rfl⟩

end ATRSpan
