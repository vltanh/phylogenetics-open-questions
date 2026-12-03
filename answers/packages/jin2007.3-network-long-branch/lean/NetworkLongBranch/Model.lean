import Mathlib

namespace NetworkLongBranch

inductive Split
  | abCD
  | acBD
  | adBC
  deriving DecidableEq, Fintype

def partner : Split → Fin 4
  | .abCD => 1
  | .acBD => 2
  | .adBC => 3

def side (q : Split) (i : Fin 4) : Prop :=
  i = 0 ∨ i = partner q

def IsInformative {k : ℕ} (χ : Fin 4 → Fin k) (q : Split) : Prop :=
  ∃ a b : Fin k, a ≠ b ∧ (∀ i, side q i → χ i = a) ∧
    (∀ i, ¬ side q i → χ i = b)

noncomputable def stateCount {k : ℕ} (χ : Fin 4 → Fin k) : ℕ :=
  (Finset.univ.image χ).card

noncomputable def siteTreeCost {k : ℕ} (q : Split) (χ : Fin 4 → Fin k) : ℕ := by
  classical
  exact if IsInformative χ q then 1 else stateCount χ - 1 +
    (if ∃ r : Split, IsInformative χ r then 1 else 0)

def stepCost {k : ℕ} (x y : Fin k) : ℕ := if x = y then 0 else 1

noncomputable def internalCost {k : ℕ} (q : Split) (χ : Fin 4 → Fin k)
    (a b : Fin k) : ℕ := by
  classical
  exact stepCost a b + ∑ i, stepCost (if side q i then a else b) (χ i)

abbrev Vertex := Fin 9
abbrev TreeEdges := List (Vertex × Vertex)

def tipVertex (i : Fin 4) : Vertex := ⟨i.val + 3, by omega⟩

def tipParent (i : Fin 4) : Vertex := if i.val < 2 then 1 else 2

/-- The transfer joins subdivision vertices 7 and 8 at the same time. -/
def explicitSwitch (donor : Fin 4) (lateral : Bool) : TreeEdges :=
  [(0, 1), (0, 2), (tipParent donor, 7), (7, tipVertex donor), (8, 3)] ++
  (if lateral then [(7, 8)] else [(1, 8)]) ++
  ((List.finRange 4).filter fun i => decide (i ≠ 0 ∧ i ≠ donor)).map
    (fun i => (tipParent i, tipVertex i))

def realized (edges : TreeEdges) (q : Split) : Prop :=
  ∃ e ∈ edges,
    (∀ i, Relation.ReflTransGen (fun a b => (a, b) ∈ edges) e.2 (tipVertex i) ↔
      side q i) ∨
    (∀ i, Relation.ReflTransGen (fun a b => (a, b) ∈ edges) e.2 (tipVertex i) ↔
      ¬ side q i)

def displaySet (q : Split) : Finset Split := {.abCD, q}

def Allowed (D : Finset Split) : Prop := .abCD ∈ D ∧ D.card ≤ 2

noncomputable def informativeMass {k : ℕ} (p : (Fin 4 → Fin k) → ℚ)
    (q : Split) : ℚ := by
  classical
  exact ∑ χ : Fin 4 → Fin k, if IsInformative χ q then p χ else 0

def massCovered (p : Split → ℚ) (D : Finset Split) : ℚ :=
  ∑ q ∈ D, p q

def sign (x : Fin 2) : ℚ := if x = 0 then 1 else -1

noncomputable def correlation (p : (Fin 4 → Fin 2) → ℚ) (i j : Fin 4) : ℚ :=
  ∑ χ : Fin 4 → Fin 2, p χ * sign (χ i) * sign (χ j)

def classCount {L : ℕ} (x : Fin L → Option Split) (q : Split) : ℕ :=
  (Finset.univ.filter (fun i => x i = some q)).card

def countGap {L : ℕ} (x : Fin L → Option Split) : ℚ :=
  (max (classCount x .abCD) (classCount x .adBC) : ℚ) -
    max (classCount x .abCD) (classCount x .acBD)

noncomputable def blockTreeCost {L k : ℕ} (q : Split)
    (characters : Fin L → Fin 4 → Fin k) : ℕ :=
  ∑ i, siteTreeCost q (characters i)

noncomputable def fixedBackboneBlockCost {L k : ℕ} (q : Split)
    (characters : Fin L → Fin 4 → Fin k) : ℕ :=
  min (blockTreeCost .abCD characters) (blockTreeCost q characters)

noncomputable def blockGap (L : ℕ) (p : Option Split → ℚ) : ℚ :=
  ∑ x : Fin L → Option Split, (∏ i, p (x i)) * countGap x

end NetworkLongBranch
