module

public import MarkedSplits.Ports
public import Mathlib.Data.Fintype.Perm

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

def width (A : Finset Arc) (S : Finset V) (w : ℕ) : Prop := ∀ R ⊆ S,
  (∀ u ∈ R, ∀ v ∈ R, u ≠ v → ¬ reaches A u v) → R.card ≤ w

def before (A : Finset Arc) (u v : V) : Bool := decide (u ≠ v ∧ reaches A u v)

def schedules (A : Finset Arc) (S : Finset V) (w : ℕ) : Finset (List V) :=
  extensions (before A) w S.card S

def pairings (X Y : Finset V) : Finset (Finset Arc) :=
  univ.image fun f : X ≃ Y => X.attach.image fun x => (x.val,(f x).val)

def widthPairings (A B : Finset Arc) (X Y : Finset V) (w : ℕ) : Finset (Finset Arc) :=
  (schedules A X w ×ˢ schedules B Y w).image fun p => (p.1.zip p.2).toFinset

end MarkedSplits
