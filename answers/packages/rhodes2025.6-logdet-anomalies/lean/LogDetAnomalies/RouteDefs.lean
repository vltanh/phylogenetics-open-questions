module

public import LogDetAnomalies.Defs

@[expose] public section
noncomputable section

namespace LogDetAnomalies

variable {E I H : Type*} [DecidableEq E]

/-- Edges of one ancestral route, from the sampled taxon toward the root. -/
def chronological (a b : E → ℝ) (R : ℝ) : ℝ → List E → Prop
  | t, [] => t ≤ R
  | t, e::es => t ≤ a e ∧ a e < b e ∧ chronological a b R (b e) es

def pathValue (a b k : E → ℝ) (s O : ℝ) (V : Finset E) : List E → ℝ
  | [] => O
  | e::es =>
    let tail := pathValue a b k s O V es
    if e ∈ V then stage s (k e) (a e) (b e) tail else tail

def meanValue [Fintype I] (a b k : E → ℝ) (s O : ℝ)
    (w : I → ℝ) (A : I → List E) (V : I → Finset E) : ℝ :=
  ∑ i, w i * pathValue a b k s O (V i) (A i)

def hitMass [Fintype I] (w : I → ℝ) (A : I → List E) (V : I → Finset E) (e : E) : ℝ :=
  ∑ i, if e ∈ A i ∧ e ∈ V i then w i else 0

def Distribution [Fintype I] (w : I → ℝ) : Prop := (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1

def boost (e : E) (u l : ℝ) (x : E) : ℝ := if x = e then u else l

def profile (p : ℝ) (v : Bool) : ℝ := if v then p else 1-p

def localLaw (p α : ℝ) (x : Bool × Bool) : ℝ :=
  (1-α) * profile p x.1 * profile p x.2 +
  if x.1 = x.2 then α * profile p x.1 else 0

abbrev Draw (H : Type*) := H → Bool × Bool

def switchProb [Fintype H] (p α : H → ℝ) (x : Draw H) : ℝ :=
  ∏ h, localLaw (p h) (α h) (x h)

def allowed (α : H → ℝ) (x : Draw H) : Prop :=
  ∀ h, α h = 1 → (x h).1 = (x h).2

def firstSwitch (x : Draw H) (h : H) : Bool := (x h).1
def secondSwitch (x : Draw H) (h : H) : Bool := (x h).2

def witness (α : H → ℝ) (A : (H → Bool) → List E)
    (B C : (H → Bool) → Finset E) : Prop :=
  ∃ x : Draw H, allowed α x ∧ ∃ e, e ∈ A (firstSwitch x) ∧
    e ∈ C (secondSwitch x) ∧ e ∉ B (secondSwitch x)

/-- A route to an edge can follow the other route from their first meeting. -/
def canSplice (α : H → ℝ) (A : (H → Bool) → List E)
    (C : (H → Bool) → Finset E) : Prop :=
  ∀ x : Draw H, allowed α x → ∀ e, e ∈ A (firstSwitch x) → e ∈ C (secondSwitch x) →
    ∃ y : Draw H, allowed α y ∧ secondSwitch y = secondSwitch x ∧
      e ∈ A (firstSwitch y) ∧ ∃ D : Finset H,
        (∀ h ∈ D, (y h).1 = (y h).2) ∧
        ∀ z : H → Bool, (∀ h ∈ D, z h = (y h).2) → e ∈ C z

end LogDetAnomalies
