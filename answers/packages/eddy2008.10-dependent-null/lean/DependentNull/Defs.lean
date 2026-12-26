module
public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace DependentNull

open scoped BigOperators

structure Machines (A Q : Type*) where
  initial : Q → ℝ
  terminal : Q → ℝ
  matrix : A → Q → Q → ℝ

def Nonnegative {A Q : Type*} (m : Machines A Q) : Prop :=
  (∀ i, 0 ≤ m.initial i) ∧ (∀ i, 0 ≤ m.terminal i) ∧ ∀ a i j, 0 ≤ m.matrix a i j

noncomputable def col {Q : Type*} [Fintype Q] (M : Q → Q → ℝ) (v : Q → ℝ) (i : Q) : ℝ :=
  ∑ j, M i j * v j

noncomputable def row {Q : Type*} [Fintype Q] (v : Q → ℝ) (M : Q → Q → ℝ) (j : Q) : ℝ :=
  ∑ i, v i * M i j

noncomputable def forward {A Q : Type*} [Fintype Q] (m : Machines A Q) (x : List A) :
    Q → ℝ :=
  x.foldl (fun v a => row v (m.matrix a)) m.initial

noncomputable def backward {A Q : Type*} [Fintype Q] (m : Machines A Q) :
    List A → Q → ℝ
  | [] => m.terminal
  | a :: x => col (m.matrix a) (backward m x)

noncomputable def weight {A Q : Type*} [Fintype Q] (m : Machines A Q) (x : List A) : ℝ :=
  ∑ i, forward m x i * m.terminal i

structure Regimes (A Q : Type*) where
  initial : Q → ℝ
  move : Q → Q → ℝ
  comp : Q → A → ℝ
  copy : Q → ℝ

def Regimes.Valid {A Q : Type*} [Fintype A] [Fintype Q] (r : Regimes A Q) : Prop :=
  (∀ i, 0 ≤ r.initial i) ∧ (∑ i, r.initial i) = 1 ∧
  (∀ i j, 0 ≤ r.move i j) ∧ (∀ i, (∑ j, r.move i j) = 1) ∧
  (∀ i a, 0 < r.comp i a) ∧ (∀ i, (∑ a, r.comp i a) = 1) ∧
  ∀ i, 0 ≤ r.copy i ∧ r.copy i < 1

noncomputable def regimeMachine {A Q : Type*} [DecidableEq A] (r : Regimes A Q) :
    Machines A (Q × Option A) where
  initial := fun (i, last) => if last = none then r.initial i else 0
  terminal := fun _ => 1
  matrix := fun a (i, last) (j, target) =>
    if target = some a then r.move i j * (match last with
      | none => r.comp i a
      | some b => (if a = b then r.copy i else 0) + (1 - r.copy i) * r.comp i a)
    else 0

def grams {A : Type*} (k : ℕ) (x : List A) : List (List A) :=
  (List.range (x.length + 1 - k)).map (fun i => (x.drop i).take k)

def SameType {A : Type*} [DecidableEq A] (k : ℕ) (x y : List A) : Prop :=
  x.length = y.length ∧ x.take k = y.take k ∧
    ∀ u : List A, (grams (k + 1) x).count u = (grams (k + 1) y).count u

noncomputable def markovSuffix {A : Type*} (step : List A → A → ℝ) (k : ℕ) (pre : List A) :
    List A → ℝ
  | [] => 1
  | a :: tail =>
    step pre a * markovSuffix step k ((pre ++ [a]).drop (pre.length + 1 - k)) tail

noncomputable def markovWeight {A : Type*} (initial : List A → ℝ)
    (step : List A → A → ℝ) (k : ℕ) (x : List A) : ℝ :=
  initial (x.take k) * markovSuffix step k (x.take k) (x.drop k)

noncomputable def suffixSum {A Q : Type*} [Fintype Q] (m : Machines A Q)
    (words : Finset (List A)) (q : Q) : ℝ :=
  ∑ x ∈ words, backward m x q

def AllowedWords {A : Type*} [DecidableEq A] (next : A → Finset (List A))
    (alphabet : Finset A) : Finset (List A) :=
  alphabet.biUnion (fun a => (next a).image (List.cons a))

noncomputable def total {X : Type*} (C : Finset X) (r : X → ℝ) : ℝ :=
  ∑ x ∈ C, r x

def Tail {X : Type*} (h r : X → ℝ) (x y : X) : Prop :=
  h y * r x ≥ h x * r y

noncomputable def pval {X : Type*} (C : Finset X) (h r : X → ℝ) (x : X) : ℝ := by
  classical
  exact total (C.filter (Tail h r x)) r / total C r

noncomputable def conditionalE {X : Type*} (C : Finset X) (h r : X → ℝ) (x : X) : ℝ :=
  h x * total C r / (r x * total C h)

def Partition {X : Type*} [DecidableEq X] (all inside outside unresolved : Finset X) : Prop :=
  Disjoint inside outside ∧ Disjoint inside unresolved ∧ Disjoint outside unresolved ∧
    inside ∪ outside ∪ unresolved = all

noncomputable def alternatingMass (q : ℝ) (m : ℕ) : ℝ :=
  q ^ (2 * m - 1)

end DependentNull
