import Mathlib

noncomputable section

namespace ClockDepth

noncomputable def quartetDiameter {L : Type*} (d : L → L → ℝ) (q : Fin 4 → L) : ℝ :=
  sSup {x | ∃ i j : Fin 4, i < j ∧ x = d (q i) (q j)}

noncomputable def diameter {L : Type*} (d : L → L → ℝ) : ℝ :=
  sSup {x | ∃ a b : L, x = d a b}

noncomputable def localDepth {L : Type*} (d : L → L → ℝ)
    (legal : (Fin 4 → L) → Prop) : ℝ :=
  sInf {x | ∃ q, legal q ∧ x = quartetDiameter d q}

noncomputable def depth {L E : Type*} (d : L → L → ℝ)
    (legal : E → (Fin 4 → L) → Prop) : ℝ :=
  sSup {x | ∃ e, x = localDepth d (legal e)}

def neighborhoodDistance {L : Type*} (length : ℝ) (radial : Fin 4 → L → ℝ)
    (q : Fin 4 → L) (i j : Fin 4) : ℝ :=
  radial i (q i) + radial j (q j) +
    (if (i.val < 2 ↔ j.val < 2) then 0 else length)

def clockFeasible {V : Type*} (ancestral : V → V → Prop)
    (observed : V → Set ℝ) (budget : ℝ) : Prop :=
  ∃ z : V → ℝ, (∀ v, 0 ≤ z v) ∧
    (∀ v w, ancestral v w → z w ≤ z v) ∧
    (∀ v x, x ∈ observed v → |z v - x| ≤ budget)

noncomputable def belowMaximum {V : Type*} (ancestral : V → V → Prop)
    (observed : V → Set ℝ) (v : V) : ℝ :=
  sSup {x | ∃ w, ancestral v w ∧ x ∈ observed w}

abbrev ArmTip (K : ℕ) := Fin 2 × Fin (K + 2)

def attachmentIndex {K : ℕ} (x : ArmTip K) : ℕ :=
  min x.2.val K

def armPendant {K : ℕ} (m M : ℝ) (x : ArmTip K) : ℝ :=
  if x.2.val < K then max (m / 8) (m - m / 4 - (x.2.val : ℝ) * (m / 8))
  else M - m / 4 - (K : ℝ) * (m / 8)

def armHeight {K : ℕ} (m M : ℝ) (x : ArmTip K) : ℝ :=
  m / 4 + (attachmentIndex x : ℝ) * (m / 8) + armPendant m M x

def armDistance {K : ℕ} (m M : ℝ) (x y : ArmTip K) : ℝ :=
  if x = y then 0
  else if x.1 = y.1 then
    |(attachmentIndex x : ℝ) - (attachmentIndex y : ℝ)| * (m / 8) +
        armPendant m M x + armPendant m M y
  else armHeight m M x + armHeight m M y

def armWitness {K : ℕ} (e : Option (Fin 2 × Fin K)) (q : Fin 4 → ArmTip K) :
    Prop :=
  match e with
  | none =>
      (q 0).1 = 0 ∧ (q 0).2.val = 0 ∧ (q 1).1 = 0 ∧ 0 < (q 1).2.val ∧
      (q 2).1 = 1 ∧ (q 2).2.val = 0 ∧ (q 3).1 = 1 ∧ 0 < (q 3).2.val
  | some (side, i) =>
      ((q 0).1 ≠ side ∨ (q 0).2.val < i.val) ∧
      (q 1).1 = side ∧ (q 1).2.val = i.val ∧
      (q 2).1 = side ∧ (q 2).2.val = i.val + 1 ∧
      (q 3).1 = side ∧ i.val + 1 < (q 3).2.val

end ClockDepth
