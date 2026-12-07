module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace TreeDomination

/-- An entry is a leaf path written as its successive edge identifiers.
    An edge identifier also identifies its nonroot head for vertex labels. -/
structure Tree (E : Type) where
  paths : List (List E)

def IsTree {E : Type} [DecidableEq E] (T : Tree E) : Prop :=
  T.paths ≠ [] ∧ T.paths.Nodup ∧
    (∀ p ∈ T.paths, p.Nodup) ∧
    (∀ p ∈ T.paths, ∀ q ∈ T.paths, ∀ e ∈ p, e ∈ q →
      p.take (p.idxOf e + 1) = q.take (q.idxOf e + 1)) ∧
    (∀ p ∈ T.paths, ∀ q ∈ T.paths, p ≠ q → p ≠ q.take p.length)

abbrev Leaves {E : Type} (T : Tree E) := Fin T.paths.length → Bool

def height {E : Type} (T : Tree E) : ℕ :=
  (T.paths.map List.length).foldr max 0

def pathEvent {E : Type} (T : Tree E) (n : ℕ) (B : Set (Fin n → ℝ)) :
    Set (E → ℝ) :=
  {x | ∃ p ∈ T.paths, ∃ hp : n ≤ p.length,
    (fun i : Fin n => x (p.get ⟨i.val, lt_of_lt_of_le i.isLt hp⟩)) ∈ B}

/-- Pemantle and Peres, Definition 1, specialized to finite rooted trees. -/
def PathDominates {E F : Type} [Fintype E] [Fintype F]
    (A : Tree E) (B : Tree F) : Prop :=
  ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ] (n : ℕ),
    0 < n → ∀ U : Set (Fin n → ℝ), MeasurableSet U →
      (MeasureTheory.Measure.pi (fun _ : F => μ)) (pathEvent B n U) ≤
        (MeasureTheory.Measure.pi (fun _ : E => μ)) (pathEvent A n U)

noncomputable def flipWeight (θ : ℝ) (flips : Bool) : ℝ :=
  if flips then (1 - θ) / 2 else (1 + θ) / 2

noncomputable def channel {E : Type} [Fintype E]
    (T : Tree E) (θ : E → ℝ) (s : Bool) (y : Leaves T) : ℝ := by
  classical
  exact ∑ x : E → Bool,
    if (fun i : Fin T.paths.length =>
        (T.paths.get i).foldl (fun sign e => Bool.xor sign (x e)) s) = y
    then ∏ e : E, flipWeight (θ e) (x e)
    else 0

/-- One stochastic matrix acts on observations and preserves both channel rows. -/
def Blackwell {A B : Type} [Fintype A] [Fintype B]
    (p : Bool → A → ℝ) (q : Bool → B → ℝ) : Prop :=
  ∃ K : A → B → ℝ, (∀ a b, 0 ≤ K a b) ∧ (∀ a, ∑ b, K a b = 1) ∧
    ∀ s b, ∑ a, p s a * K a b = q s b

noncomputable def hinge {A : Type} [Fintype A] (p : Bool → A → ℝ) (t : ℝ) : ℝ :=
  (∑ y, max 0 (|p true y - p false y| - t * (p true y + p false y))) / 2

def Stochastic {A : Type} [Fintype A] (p : Bool → A → ℝ) : Prop :=
  (∀ s a, 0 ≤ p s a) ∧ ∀ s, ∑ a, p s a = 1

def SignSymmetric {A : Type} (p : Bool → A → ℝ) : Prop :=
  ∃ flip : A ≃ A, ∀ s a, p (!s) (flip a) = p s a

noncomputable def broadcast {E : Type} [Fintype E] (T : Tree E) (θ : ℝ) :=
  channel T (fun _ => θ)

-- Use an independent edge identifier for every location along every arm.
def stringy {E : Type} (T : Tree E) : Tree (Fin T.paths.length × Fin (height T)) :=
  ⟨(List.finRange T.paths.length).map fun i =>
    ((List.finRange (height T)).filter fun j => j.val < (T.paths.get i).length).map
      fun j => (i, j)⟩

def copyRates {E : Type} (T : Tree E) (θ : E → ℝ)
    (e : Fin T.paths.length × Fin (height T)) : ℝ :=
  match (T.paths.get e.1)[e.2.val]? with
  | some edge => θ edge
  | none => 0

def P : Tree (Fin 6) := ⟨[[0, 2], [0, 3], [1, 4], [1, 5]]⟩
def Q : Tree (Fin 6) := ⟨[[0, 2], [1, 3], [1, 4], [1, 5]]⟩
def C : Tree (Fin 3) := ⟨[[0], [1, 2]]⟩
def D : Tree (Fin 4) := ⟨[[0, 1], [2, 3]]⟩
def U : Tree (Fin 14) :=
  ⟨[[0, 6], [0, 7], [0, 8], [1, 9], [2, 10], [3, 11], [4, 12], [5, 13]]⟩
def V : Tree (Fin 12) :=
  ⟨[[0, 4], [0, 5], [1, 6], [1, 7], [2, 8], [2, 9], [3, 10], [3, 11]]⟩

noncomputable def binarySymmetric (θ : ℝ) (s x : Bool) : ℝ :=
  if s = x then (1 + θ) / 2 else (1 - θ) / 2

noncomputable def independentArms (a b : ℝ) (s : Bool) (x : Bool × Bool) : ℝ :=
  binarySymmetric a s x.1 * binarySymmetric b s x.2

noncomputable def balancedHinge (r : ℝ) : ℝ :=
  r * (1 - r) * (1 + 3 * r) / (4 * (1 + r))

noncomputable def unbalancedHinge (r : ℝ) : ℝ :=
  let s := 2 * r / (1 + r)
  (r - s + (1 - s * r) * (r * (3 - r) / 2)) / 2

noncomputable def balancedMaximum (r : ℝ) : ℝ :=
  4 * r * (1 + r) / (1 + 2 * r + 5 * r ^ 2)

noncomputable def unbalancedMaximum (r : ℝ) : ℝ := 4 * r / (1 + r) ^ 2

def noHit (d : ℕ) : ℚ :=
  let δ : ℚ := 1 / 16
  δ ^ 2 + (1 - δ ^ 2) * δ ^ d

end TreeDomination
