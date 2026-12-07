import Mathlib

open scoped BigOperators

namespace DiagonalOdds

noncomputable section

structure Model (A : Type*) where
  initial : A → ℝ
  transition : A → A → ℝ

def Model.Valid {A : Type*} [Fintype A] (Q : Model A) : Prop :=
  (∀ a, 0 < Q.initial a) ∧ (∑ a, Q.initial a) = 1 ∧
  (∀ a b, 0 < Q.transition a b) ∧ ∀ a, (∑ b, Q.transition a b) = 1

def Model.Stationary {A : Type*} [Fintype A] (Q : Model A) : Prop :=
  ∀ b, (∑ a, Q.initial a * Q.transition a b) = Q.initial b

def independent {A B : Type*} (X : Model A) (Y : Model B) : Model (A × B) :=
  ⟨fun a => X.initial a.1 * Y.initial a.2,
    fun a b => X.transition a.1 b.1 * Y.transition a.2 b.2⟩

def iid {A : Type*} (v : A → ℝ) : Model A := ⟨v, fun _ => v⟩

def fittedModel {A : Type*} [Fintype A] (Q₀ : Model A) (C₀ : A → ℝ) (C : A → A → ℝ)
    (η : ℝ) : Model A :=
  ⟨fun a => (C₀ a + η * Q₀.initial a) / ((∑ b, C₀ b) + η),
   fun a b => (C a b + η * Q₀.transition a b) / ((∑ c, C a c) + η)⟩

def tailProbability {A : Type*} (Q : Model A) (a : A) : List A → ℝ
  | [] => 1
  | b :: rest => Q.transition a b * tailProbability Q b rest

def wordProbability {A : Type*} (Q : Model A) : List A → ℝ
  | [] => 1
  | a :: rest => Q.initial a * tailProbability Q a rest

def odds {A : Type*} (Q₀ Q₁ : Model A) (word : List A) : ℝ :=
  wordProbability Q₁ word / wordProbability Q₀ word

def boundaryScore {A : Type*} (Q₀ Q₁ : Model A) (a : A) : ℝ :=
  Real.log (Q₁.initial a / Q₀.initial a)

def stepScore {A : Type*} (Q₀ Q₁ : Model A) (a b : A) : ℝ :=
  Real.log (Q₁.transition a b / Q₀.transition a b)

def tailScore {A : Type*} (Q₀ Q₁ : Model A) (a : A) : List A → ℝ
  | [] => 0
  | b :: rest => stepScore Q₀ Q₁ a b + tailScore Q₀ Q₁ b rest

def prefixMass {A : Type*} [Fintype A] (Q₀ Q₁ : Model A) (H : ℕ) (u : ℝ) : ℝ := by
  classical
  exact ∑ word : Fin H → A,
    if ∃ l : ℕ, 1 ≤ l ∧ l ≤ H ∧ u ≤ odds Q₀ Q₁ ((List.ofFn word).take l)
    then wordProbability Q₀ (List.ofFn word) else 0

structure Fragment where
  i : ℕ
  j : ℕ
  length : ℕ

def Fragment.Before (D E : Fragment) : Prop :=
  D.i + D.length ≤ E.i ∧ D.j + D.length ≤ E.j

def Fragment.Fits (D : Fragment) (m n : ℕ) : Prop :=
  0 < D.length ∧ D.i + D.length ≤ m ∧ D.j + D.length ≤ n

def diagonal {A B : Type*} (x : List A) (y : List B) (D : Fragment) : List (A × B) :=
  ((x.drop D.i).zip (y.drop D.j)).take D.length

def scanMass {A B : Type*} [Fintype A] [Fintype B] (X : Model A) (Y : Model B)
    (Q₁ : Model (A × B)) (m n : ℕ) (u : ℝ) : ℝ := by
  classical
  exact ∑ x : Fin m → A, ∑ y : Fin n → B,
    if ∃ D : Fragment, D.Fits m n ∧
      u ≤ odds (independent X Y) Q₁ (diagonal (List.ofFn x) (List.ofFn y) D)
    then wordProbability X (List.ofFn x) * wordProbability Y (List.ofFn y) else 0

def chainValid (chain : List Fragment) (m n : ℕ) : Prop :=
  chain.Pairwise Fragment.Before ∧ ∀ D ∈ chain, D.Fits m n

def chainScore {A B : Type*} (Q₀ Q₁ : Model (A × B)) (x : List A) (y : List B)
    (penalty : ℝ) (chain : List Fragment) : ℝ :=
  (chain.map (fun D => Real.log (odds Q₀ Q₁ (diagonal x y D)) - penalty)).sum

/-- Recurrence defining the two values at each grid cell. -/
def grid (beginning step : ℕ → ℕ → ℝ) : (m n : ℕ) → ℝ × Option ℝ
  | 0, _ => (0, none)
  | _, 0 => (0, none)
  | i + 1, j + 1 =>
    let earlier := grid beginning step i j
    let start := earlier.1 + beginning i j
    let ending := match earlier.2 with
      | none => start
      | some z => max start (z + step i j)
    (max ending (max (grid beginning step i (j + 1)).1 (grid beginning step (i + 1) j).1), some ending)
termination_by m n => m + n
decreasing_by all_goals omega

def gridBoundary {A B : Type*} [Inhabited A] [Inhabited B] (Q₀ Q₁ : Model (A × B))
    (x : List A) (y : List B) (penalty : ℝ) (i j : ℕ) : ℝ :=
  boundaryScore Q₀ Q₁ (x[i]?.getD default, y[j]?.getD default) - penalty

def gridStep {A B : Type*} [Inhabited A] [Inhabited B] (Q₀ Q₁ : Model (A × B))
    (x : List A) (y : List B) (i j : ℕ) : ℝ :=
  stepScore Q₀ Q₁ (x[i - 1]?.getD default, y[j - 1]?.getD default)
    (x[i]?.getD default, y[j]?.getD default)

def relativeEntropy {A : Type*} [Fintype A] (v q : A → ℝ) : ℝ :=
  ∑ a, v a * Real.log (v a / q a)

def adjacentInformation {A : Type*} [Fintype A] (Q₁ : Model A) : ℝ :=
  ∑ a, Q₁.initial a * relativeEntropy (Q₁.transition a) Q₁.initial

def logMean {A : Type*} [Fintype A] (truth Q₀ Q₁ : Model A) (l : ℕ) : ℝ :=
  ∑ x : Fin l → A, wordProbability truth (List.ofFn x) * Real.log (odds Q₀ Q₁ (List.ofFn x))

abbrev BinaryPair := Fin 2 × Fin 2

def uniformBinaryRows : Model BinaryPair := iid (fun _ => 1 / 4)

def parityAlternative : Model BinaryPair :=
  ⟨fun _ => 1 / 4,
   fun a b => if decide (a.1 = a.2) = decide (b.1 = b.2) then 3 / 8 else 1 / 8⟩

end
end DiagonalOdds
