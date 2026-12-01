import Mathlib

/-! Definitions shared literally with the independent Palomar challenge.
The formal development is relative to the published split-face and SPR-edge
theorems, supplied as explicit hypotheses; it introduces no new axioms. -/

-- BEGIN SHARED DEFINITIONS
namespace TBRAdjacency

abbrev Component (A : Type*) := (Sum (A × A) A) → ℝ
abbrev Joined (A B : Type*) := (Sum (A × A) (Sum (B × B) (A × B))) → ℝ

def profile {A : Type*} (u : Component A) (a : A) : ℝ := u (.inr a)

def Normalized {A : Type*} [Fintype A] (u : Component A) : Prop :=
  ∑ a, profile u a = 1

def glue {A B : Type*} (u : Component A) (v : Component B) : Joined A B
  | .inl aa => u (.inl aa)
  | .inr (.inl bb) => v (.inl bb)
  | .inr (.inr (a, b)) => profile u a * profile v b

def Exposes {I E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : I → E) (f : E →ₗ[ℝ] ℝ) (m : ℝ) (P : I → Prop) : Prop :=
  (∀ i, f (w i) ≤ m) ∧ (∀ i, f (w i) = m ↔ P i)

/-- Two distinct, present vertices isolated by one supporting linear
functional. This is an edge of the convex hull of the finite range of `w`. -/
def ExposedEdge {I E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : I → E) (x y : E) : Prop :=
  x ≠ y ∧ (∃ i, w i = x) ∧ (∃ j, w j = y) ∧
    ∃ f : E →ₗ[ℝ] ℝ, ∃ m : ℝ,
      Exposes w f m (fun i => w i = x ∨ w i = y)

def Four {A B : Type*} (u₀ u₁ : Component A) (v₀ v₁ : Component B)
    (x : Joined A B) : Prop :=
  x = glue u₀ v₀ ∨ x = glue u₀ v₁ ∨ x = glue u₁ v₀ ∨ x = glue u₁ v₁

def Diagonal {A B : Type*} (u₀ u₁ : Component A) (v₀ v₁ : Component B)
    (x : Joined A B) : Prop := x = glue u₀ v₀ ∨ x = glue u₁ v₁

def scalarScore (a b c d p q : ℝ) : ℝ :=
  (a - b) * (c - d) * (4 * p * q - 2 * (c + d) * p - 2 * (a + b) * q)

/-- A literal rooted binary component. Leaf labels can be arbitrary; the tree
application uses globally distinct labels. -/
inductive RTree (A : Type*) where
  | leaf : A → RTree A
  | fork : RTree A → RTree A → RTree A
deriving DecidableEq

noncomputable def rootProfile {A : Type*} [DecidableEq A] : RTree A → A → ℝ
  | .leaf b, a => if a = b then 1 else 0
  | .fork l r, a => (rootProfile l a + rootProfile r a) / 2

def leafset {A : Type*} [DecidableEq A] : RTree A → Finset A
  | .leaf a => {a}
  | .fork l r => leafset l ∪ leafset r

noncomputable def insideWeight {A : Type*} [DecidableEq A] : RTree A → A → A → ℝ
  | .leaf _, _, _ => 0
  | .fork l r, a, b => insideWeight l a b + insideWeight r a b +
      (rootProfile l a * rootProfile r b + rootProfile r a * rootProfile l b) / 2

noncomputable def encode {A : Type*} [DecidableEq A] (t : RTree A) : Component A
  | .inl (a, b) => insideWeight t a b
  | .inr a => rootProfile t a

def rightComb {A : Type*} : List (RTree A) → RTree A → RTree A
  | [], r => r
  | s :: ss, r => .fork s (rightComb ss r)

def leftComb {A : Type*} : RTree A → List (RTree A) → RTree A
  | l, [] => l
  | l, s :: ss => leftComb (.fork l s) ss

def oldRoot {A : Type*} (l : RTree A) (ss : List (RTree A)) (r : RTree A) :=
  RTree.fork l (rightComb ss r)

def newRoot {A : Type*} (l : RTree A) (ss : List (RTree A)) (r : RTree A) :=
  RTree.fork (leftComb l ss) r

section Marginals

variable {A B : Type*} [Fintype A] [Fintype B]

def crossSum : Joined A B →ₗ[ℝ] ℝ :=
  ∑ a, ∑ b, LinearMap.proj (.inr (.inr (a,b)))

/-- Linear contraction of the B side to one marked leaf. -/
def leftProj : Joined A B →ₗ[ℝ] Component A where
  toFun x := fun c => match c with
    | .inl aa => x (.inl aa)
    | .inr a => ∑ b, x (.inr (.inr (a, b)))
  map_add' x y := by
    ext c
    cases c <;> simp [Finset.sum_add_distrib]
  map_smul' z x := by
    ext c
    cases c <;> simp [Finset.mul_sum]

/-- Linear contraction of the A side to one marked leaf. -/
def rightProj : Joined A B →ₗ[ℝ] Component B where
  toFun x := fun c => match c with
    | .inl bb => x (.inr (.inl bb))
    | .inr b => ∑ a, x (.inr (.inr (a, b)))
  map_add' x y := by
    ext c
    cases c <;> simp [Finset.sum_add_distrib]
  map_smul' z x := by
    ext c
    cases c <;> simp [Finset.mul_sum]

/-- A linear correlation objective. The extra positive-square factor avoids
division and automatically handles either sign of each profile difference. -/
def correlation (a b c d : ℝ) (i : A) (j : B) : Joined A B →ₗ[ℝ] ℝ :=
  ((a-b)*(c-d)) •
    ((4 : ℝ) • LinearMap.proj (.inr (.inr (i,j))) -
     (2*(c+d)) • ((LinearMap.proj (.inr i)).comp leftProj) -
     (2*(a+b)) • ((LinearMap.proj (.inr j)).comp rightProj))

end Marginals

end TBRAdjacency
-- END SHARED DEFINITIONS
