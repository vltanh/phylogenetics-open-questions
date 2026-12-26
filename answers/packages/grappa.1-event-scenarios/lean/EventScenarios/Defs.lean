import Mathlib

namespace EventScenarios

structure Marker where
  family : ℕ
  negative : Bool
  founder : ℕ

abbrev Word := List Marker
abbrev Observations := List (ℕ × Word)

def negate (m : Marker) : Marker := { m with negative := !m.negative }

def flip (w : Word) : Word := w.reverse.map negate

def project (keep : Finset ℕ) (w : Word) : Word :=
  w.filter fun item => decide (item.founder ∈ keep)

inductive Edit (segmentLoss : Bool) : Word → Word → Prop
  | insert (before after : Word) (m : Marker)
      (h : m.family ∉ (before ++ after).map Marker.family) :
      Edit segmentLoss (before ++ after) (before ++ [m] ++ after)
  | delete (before block after : Word) (hb : block ≠ [])
      (hc : segmentLoss = false → block.length = 1) :
      Edit segmentLoss (before ++ block ++ after) (before ++ after)
  | duplicate (before block after : Word) (h : block ≠ []) :
      Edit segmentLoss (before ++ block ++ after) (before ++ block ++ block ++ after)
  | reverse (before block after : Word) (h : block ≠ []) :
      Edit segmentLoss (before ++ block ++ after) (before ++ flip block ++ after)
  | transpose (before first second after : Word) (hf : first ≠ []) (hs : second ≠ []) :
      Edit segmentLoss (before ++ first ++ second ++ after)
        (before ++ second ++ first ++ after)

def allowed (families : Option (Finset ℕ)) (cap : Option ℕ) (w : Word) : Prop :=
  (∀ f, families = some f → ∀ marker ∈ w, marker.family ∈ f) ∧
  (∀ n, cap = some n → w.length ≤ n)

inductive Route (segmentLoss : Bool) (families : Option (Finset ℕ))
    (cap : Option ℕ) : Word → Word → ℕ → Prop
  | empty {w : Word} (h : allowed families cap w) :
      Route segmentLoss families cap w w 0
  | step {w u v : Word} {n : ℕ} (h : allowed families cap w)
      (move : Edit segmentLoss w u) (tail : Route segmentLoss families cap u v n) :
      Route segmentLoss families cap w v (n + 1)

/-- Observations do not record founder identifiers. -/
def visible (w : Word) : List (ℕ × Bool) :=
  w.map fun marker => (marker.family, marker.negative)

inductive History (segmentLoss : Bool) (families : Option (Finset ℕ))
    (cap : Option ℕ) : Observations → Word → ℕ → Prop
  | terminal (taxon : ℕ) (w observed : Word)
      (hAllowed : allowed families cap w) (hObserved : visible w = visible observed) :
      History segmentLoss families cap [(taxon, observed)] w 0
  | fork {left right : Observations} {w u v : Word} {e₁ e₂ c₁ c₂ : ℕ}
      (leftRoute : Route segmentLoss families cap w u e₁)
      (rightRoute : Route segmentLoss families cap w v e₂)
      (leftTree : History segmentLoss families cap left u c₁)
      (rightTree : History segmentLoss families cap right v c₂) :
      History segmentLoss families cap (left ++ right) w (e₁ + e₂ + c₁ + c₂)

def feasible (segmentLoss : Bool) (families : Option (Finset ℕ)) (cap : Option ℕ)
    (observed : Observations) (budget : ℕ) : Prop :=
  ∃ leaves root score, leaves.Perm observed ∧ score ≤ budget ∧
    History segmentLoss families cap leaves root score

def observedFamilies (obs : Observations) : Finset ℕ :=
  (obs.flatMap fun (_, w) => w.map Marker.family).toFinset

def totalLength (obs : Observations) : ℕ := (obs.map fun (_, w) => w.length).sum

def maximumLength (obs : Observations) : ℕ :=
  (obs.map fun (_, w) => w.length).foldl max 0

def cutoff (segmentLoss : Bool) (obs : Observations) (k : ℕ) : ℕ :=
  let founderBound := totalLength obs * 2 ^ k
  if segmentLoss then founderBound else min founderBound (maximumLength obs + k)

end EventScenarios
