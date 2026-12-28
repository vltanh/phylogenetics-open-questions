import ATRSpan.Tree

noncomputable section
open scoped BigOperators
namespace ATRSpan

variable {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ]

theorem sum_function_sum [DecidableEq α] [DecidableEq β] (f : (α ⊕ β → κ) → ℝ) :
    (∑ z, f z) = ∑ u : α → κ, ∑ v : β → κ, f (Sum.elim u v) := by
  calc
    _ = ∑ p : (α → κ) × (β → κ), f (Sum.elim p.1 p.2) := by
      exact ((Equiv.sumArrowEquivProdArrow α β κ).symm.sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

theorem sum_function_unit (f : (Unit → κ) → ℝ) :
    (∑ z, f z) = ∑ r : κ, f (fun _ => r) := by
  exact ((Equiv.funUnique Unit κ).symm.sum_comp f).symm

variable [DecidableEq κ]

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

/-- Ordinary conditional likelihood, obtained recursively by summing each child state. -/
def message : (t : Shape) → (Shape.Edge t → Kernel κ) → (Shape.Leaf t → κ) → κ → ℝ
  | .leaf, _, x, a => if a = x () then 1 else 0
  | .fork l r, M, x, a =>
      (∑ b, leftRootKernel M a b * message l (leftKernels M) (leftPattern x) b) *
      (∑ b, rightRootKernel M a b * message r (rightKernels M) (rightPattern x) b)

theorem treeLaw_leaf (w : κ → ℝ) (M : Shape.Edge .leaf → Kernel κ)
    (x : Shape.Leaf .leaf → κ) : treeLaw w .leaf M x = w (x ()) := by
  let e : κ ≃ (Shape.Vertex .leaf → κ) := (Equiv.funUnique Unit κ).symm
  unfold treeLaw
  rw [← e.sum_comp]
  change (∑ a : κ, w a *
      (∏ _i : Unit, if a = x () then (1:ℝ) else 0) *
      ∏ i : PEmpty, M i a a) = w (x ())
  simp

/-- Exact pruning identity for the full latent-state sum; no stochastic assumptions. -/
theorem treeLaw_fork (w : κ → ℝ) (l r : Shape)
    (M : Shape.Edge (.fork l r) → Kernel κ) (x : Shape.Leaf (.fork l r) → κ) :
    treeLaw w (.fork l r) M x =
      ∑ a : κ, w a *
        treeLaw (leftRootKernel M a) l (leftKernels M) (leftPattern x) *
        treeLaw (rightRootKernel M a) r (rightKernels M) (rightPattern x) := by
  let e : (κ × ((l.Vertex → κ) × (r.Vertex → κ))) ≃ (Shape.Vertex (.fork l r) → κ) :=
    (Equiv.prodCongr (Equiv.funUnique Unit κ).symm
      (Equiv.sumArrowEquivProdArrow l.Vertex r.Vertex κ).symm).trans
      (Equiv.sumArrowEquivProdArrow Unit (l.Vertex ⊕ r.Vertex) κ).symm
  have he (a : κ) (z₁ : l.Vertex → κ) (z₂ : r.Vertex → κ) :
      e (a,z₁,z₂) = Sum.elim (fun _ : Unit => a) (Sum.elim z₁ z₂) := rfl
  conv_lhs =>
    unfold treeLaw
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, he]
  have hLeaf :
      ∀ f : Shape.Leaf (.fork l r) → ℝ, (∏ i, f i) =
      (∏ i : l.Leaf, f (Sum.inl i)) * ∏ i : r.Leaf, f (Sum.inr i) :=
    fun f => Fintype.prod_sum_type (show l.Leaf ⊕ r.Leaf → ℝ from f)
  have hEdge :
      ∀ f : Shape.Edge (.fork l r) → ℝ, (∏ i, f i) =
      (f (Sum.inl (Sum.inl ())) * ∏ i : l.Edge, f (Sum.inl (Sum.inr i))) *
      (f (Sum.inr (Sum.inl ())) * ∏ i : r.Edge, f (Sum.inr (Sum.inr i))) := by
    intro f
    let g : (Unit ⊕ l.Edge) ⊕ (Unit ⊕ r.Edge) → ℝ := f
    change (∏ i, g i) = _
    simp only [Fintype.prod_sum_type, Fintype.prod_unique] <;> rfl
  simp only [treeLaw, observationMask, hLeaf, hEdge, show Shape.root (.fork l r) = Sum.inl () from rfl, Shape.source,
    Shape.target, Shape.leafVertex, Sum.elim_inl, Sum.elim_inr, leftKernels, rightKernels,
    leftRootKernel, rightRootKernel, leftPattern, rightPattern]
  apply Finset.sum_congr rfl
  intro a _
  conv_rhs => rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z₁ _
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z₂ _
  ring!

theorem treeLaw_eq_message (t : Shape) :
    ∀ (w : κ → ℝ) (M : Shape.Edge t → Kernel κ) (x : Shape.Leaf t → κ),
      treeLaw w t M x = ∑ a, w a * message t M x a := by
  induction t with
  | leaf =>
    intro w M x
    rw [treeLaw_leaf]
    simp [message]
  | fork l r hl hr =>
    intro w M x
    rw [treeLaw_fork]
    simp_rw [hl, hr]
    simp only [message]
    apply Finset.sum_congr rfl
    intro a _
    ring

end ATRSpan
