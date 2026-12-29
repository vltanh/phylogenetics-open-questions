module

public import SoftwiredCounting.FormulaDefs

@[expose] public section

namespace SoftwiredCounting

/-- Parental choices on selector arcs, arm junctions, terminal junctions and markers. -/
structure Wiring (n m t q : ℕ) where
  source : Fin n → Bool
  arm : Taps m
  lamp : Lamps m t
  marker : Fin q → Bool

inductive Position (V : Type) (q : ℕ)
  | row (b : Bool) (depth : Fin (q + 1))
  | marker (index : Fin q)
  | interior (v : V)

variable {V : Type} {n d m t q : ℕ}

abbrev Interior (V : Type) (n d m t q : ℕ) :=
  Wiring n m t q → V → CoreTape d m t

def monoTape (d m t q : ℕ) (v : Bool) : Tape d m t q :=
  (((fun _ => v), (fun _ => v), (fun _ _ => v)), fun _ => v)

/-- Descendant sets in a switching, with unrestricted detail below the marker spines. -/
def traceTape (G : Panel n d m) (A : Interior V n d m t q) (s : Wiring n m t q) :
    Position V q → Tape d m t q
  | .row b j =>
      let z := fun i : Fin q => decide (j.val ≤ i.val ∧ s.marker i = b)
      let path := fun e k => G.port e (s.lamp e k) (s.arm e (s.lamp e k))
      ((sideBit b, fun i => sideBit b (s.source (G.label i)),
          fun e k => sideBit b (valueAt s.source (path e k))),z)
  | .marker i =>
      (((fun _ => false), (fun _ => false), (fun _ _ => false)),fun j => decide (j = i))
  | .interior v => (A s v, fun _ => false)

noncomputable def traceFamily (G : Panel n d m) (A : Interior V n d m t q) :
    Finset (Tape d m t q) := by
  classical
  exact Finset.univ.filter fun c => c ≠ monoTape d m t q false ∧ c ≠ monoTape d m t q true ∧
    ∃ s u, c = traceTape G A s u

end SoftwiredCounting
