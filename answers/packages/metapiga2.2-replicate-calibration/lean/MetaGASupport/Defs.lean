import Mathlib

noncomputable section

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory

namespace MetaGASupport

def relativeChange (x y : ℝ) : ℝ :=
  if max x y = 0 then 0 else |x - y| / max x y

def mre {A : Type} (shown : Finset A) (f g : A → ℝ) : ℝ :=
  (∑ a ∈ shown, relativeChange (f a) (g a)) / shown.card

def bernoulli (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

def pathMass {n : ℕ} (p : ℝ) (path : Fin n → Bool) : ℝ :=
  ∏ i, bernoulli p (path i)

def occurrenceCount {n : ℕ} (path : Fin n → Bool) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => (i : ℕ) < t ∧ path i = true).card

def quartetStop (path : Fin 3 → Bool) : ℕ :=
  if path 0 = path 1 then 2 else 3

def stoppedSupport (path : Fin 3 → Bool) : ℝ :=
  (occurrenceCount path (quartetStop path) : ℝ) / (quartetStop path : ℝ)

def likelihood (n k : ℕ) (p : ℝ) : ℝ := p ^ k * (1 - p) ^ (n - k)

def betaMixture (n k : ℕ) : ℝ := 1 / ((n + 1 : ℝ) * n.choose k)

def rejects (n k : ℕ) (p α : ℝ) : Prop :=
  likelihood n k p ≤ α * betaMixture n k

noncomputable def crossingMass (horizon : ℕ) (p α : ℝ) : ℝ := by
  classical
  exact ∑ path : Fin horizon → Bool,
    if ∃ t : ℕ, 1 ≤ t ∧ t ≤ horizon ∧ rejects t (occurrenceCount path t) p α
      then pathMass p path else 0

abbrev FiveSplit := {s : Finset (Fin 5) // s.card = 2}

def adjacent (u v : FiveSplit) : Prop := Disjoint u.val v.val

noncomputable def neighbors (I : Finset FiveSplit) : Finset FiveSplit := by
  classical
  exact Finset.univ.filter fun u => ∃ v ∈ I, adjacent u v

def independent (I : Finset FiveSplit) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ adjacent u v

def law (w : FiveSplit → FiveSplit → ℝ) : Prop :=
  (∀ u v, 0 ≤ w u v ∧ w u v = w v u ∧ (¬ adjacent u v → w u v = 0)) ∧
  (∑ u, ∑ v, w u v) = 2

def splitMass (w : FiveSplit → FiveSplit → ℝ) (u : FiveSplit) : ℝ := ∑ v, w u v

def treeTV (w z : FiveSplit → FiveSplit → ℝ) : ℝ :=
  (∑ u, ∑ v, |w u v - z u v|) / 4

def fullSupport (w : FiveSplit → FiveSplit → ℝ) : Prop :=
  ∀ u v, adjacent u v → 0 < w u v

end MetaGASupport
