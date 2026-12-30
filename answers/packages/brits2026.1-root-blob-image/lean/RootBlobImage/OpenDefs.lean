module

public import RootBlobImage.PathDefs

@[expose] public section
noncomputable section
namespace RootBlobImage

def PositiveLaw {X : Type*} [Fintype X] (G : Set (Equiv.Perm X)) (μ : X → ℝ) : Prop :=
  (∀ x, 0 < μ x) ∧ (∑ x, μ x) = 1 ∧ ∀ g ∈ G, ∀ x, μ (g x) = μ x

def OpenKernel {X : Type*} [Fintype X] (G : Set (Equiv.Perm X)) (M : X → X → ℝ) : Prop :=
  (∀ x y, 0 < M x y) ∧ (∀ x, ∑ y, M x y = 1) ∧
  ∀ g ∈ G, ∀ x y, M (g x) (g y) = M x y

def PositiveJoint {X : Type*} [Fintype X] (G : Set (Equiv.Perm X)) (J : X → X → ℝ) : Prop :=
  (∀ x y, 0 < J x y) ∧ (∑ x, ∑ y, J x y) = 1 ∧
  ∀ g ∈ G, ∀ x y, J (g x) (g y) = J x y

def refresh {X : Type*} [DecidableEq X] (μ : X → ℝ) (t : ℝ) (x y : X) : ℝ :=
  (if x = y then t else 0) + (1-t) * μ y

def composeK {X : Type*} [Fintype X] (A B : X → X → ℝ) (x y : X) : ℝ :=
  ∑ z, A x z * B z y

/-- A mixture of paths with a common final transition at the second outlet. -/
def outletLaw {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
    (w : I → ℝ) (d : I → ℕ) (μ : X → ℝ) (t : ℝ) (B : X → X → ℝ) (x y : X) : ℝ :=
  ∑ i, w i * (μ x * composeK (refresh μ (t ^ d i)) B x y)

end RootBlobImage
end
