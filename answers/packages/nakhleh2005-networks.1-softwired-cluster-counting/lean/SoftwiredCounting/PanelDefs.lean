module

public import Mathlib

@[expose] public section

namespace SoftwiredCounting

/-- A gate has two input pairs. The fixed input belongs to the false side. -/
structure Panel (n d m : ℕ) where
  label : Fin d → Fin n
  port : Fin m → Bool → Bool → Option (Fin n)

abbrev Taps (m : ℕ) := Fin m → Bool → Bool
abbrev Lamps (m t : ℕ) := Fin m → Fin t → Bool
abbrev Pattern (d m t : ℕ) := (Fin d → Bool) × Lamps m t

variable {n d m : ℕ} (G : Panel n d m)

def valueAt (a : Fin n → Bool) : Option (Fin n) → Bool
  | none => false
  | some v => a v

def marked (a : Fin n → Bool) (e : Fin m) (b c : Bool) : Bool :=
  valueAt a (G.port e b c)

def Mixed (a : Fin n → Bool) (e : Fin m) : Prop :=
  ∀ u : Bool, ∃ b c, marked G a e b c = u

def view (a : Fin n → Bool) (v : Fin d) : Bool := a (G.label v)

noncomputable def projections : Finset (Fin d → Bool) := by
  classical
  exact (Finset.univ.filter (fun a => ∀ e, Mixed G a e)).image (view G)

def panelRead {t : ℕ} (a : Fin n → Bool) (p : Taps m) (r : Lamps m t) :
    Pattern d m t :=
  (view G a, fun e i => marked G a e (r e i) (p e (r e i)))

noncomputable def readings (t : ℕ) : Finset (Pattern d m t) := by
  classical
  exact Finset.univ.filter fun w => ∃ a p r, panelRead G a p r = w

/-- A visible output together with its side anchors and independent marker leaves. -/
abbrev CoreTape (d m t : ℕ) := (Bool → Bool) × Pattern d m t
abbrev Tape (d m t q : ℕ) := CoreTape d m t × (Fin q → Bool)

def sideBit (b x : Bool) : Bool := decide (x = b)

def sideTape {t q : ℕ} (b : Bool) (w : Pattern d m t) (z : Fin q → Bool) :
    Tape d m t q :=
  ((sideBit b, (fun i => sideBit b (w.1 i)), fun e j => sideBit b (w.2 e j)), z)

/-- Vertices off the marker spines either see no marker or a single marker alone. -/
def LocalTape {t q : ℕ} (c : Tape d m t q) : Prop :=
  (∀ i, c.2 i = false) ∨
    ∃ i : Fin q, c = (((fun _ => false), (fun _ => false), (fun _ _ => false)),
      fun j => decide (j = i))

def Routed (t q : ℕ) (F : Finset (Tape d m t q)) : Prop :=
  (∀ (a : Fin n → Bool) (p : Taps m) (r : Lamps m t) (b : Bool) (z : Fin q → Bool),
    sideTape b (panelRead G a p r) z ∈ F) ∧
  ∀ c ∈ F, LocalTape c ∨
    ∃ (a : Fin n → Bool) (p : Taps m) (r : Lamps m t) (b : Bool) (z : Fin q → Bool),
      c = sideTape b (panelRead G a p r) z

end SoftwiredCounting
