module

public import NetworkNodalBounds.Program

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

abbrev Pairs (n : ℕ) := Fin n × Fin n

def places (n : ℕ) := univ.filter (fun x : Pairs n => x.1 ≠ x.2)

namespace Plan
variable {n : ℕ} (p : Plan n)

def travel (allow : p.Port → Prop) : ℕ → p.Port → p.Port → Prop
  | 0, x, y => x = y ∧ allow x
  | t+1, x, y => travel allow t x y ∨ (allow x ∧ ∃ z, p.link x z ∧ travel allow t z y)

def connected (x y : p.Port) := p.travel (fun _ => True) (2*n) x y

def required (x : p.Port) (i : Fin n) :=
  ¬ p.travel (fun y => x ≠ y) (2*n) (p.head p.val.root) (p.tip i)

def candidate (i j : Fin n) (x : p.Port) :=
  p.connected x (p.tip i) ∧ p.connected x (p.tip j) ∧ (p.required x i ∨ p.required x j)

def latest (i j : Fin n) (x : p.Port) :=
  p.candidate i j x ∧ ∀ y, p.candidate i j y → p.connected y x

def enough (i j : Fin n) (t : ℕ) :=
  ∃ x, p.latest i j x ∧ p.travel (fun _ => True) t x (p.tip i)

def entryLength (i j : Fin n) := ((range (2*n)).filter fun t => ¬ p.enough i j t).card

def side (s : Finset (Pairs n)) : ℕ :=
  ∑ x ∈ places n, if x ∈ s then p.entryLength x.1 x.2 else 2*n - p.entryLength x.1 x.2

end Plan

def supportValue {n : ℕ} (s : Finset (Pairs n)) :=
  (@univ (Plan n) inferInstance).sup (fun p => p.side s)

def diameterFormula (n : ℕ) :=
  univ.sup (fun s : Finset (Pairs n) => supportValue s + supportValue (univ \ s))
    - (places n).card * (2*n)

end NetworkNodalBoundsChallenge
