module

public import BoundaryTrees.Channels

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type}

def groupSum [Fintype X] {Y : Type} [DecidableEq Y] (P : X → Y) (g : X → Character) :
    Y → Character := fun y => ∑ x with P x = y, g x

def carried {Y : Type} (P : X → Y) (r : X → Character) :=
  ∃ d : Y → Character, d ∘ P = r

def diverse (r : X → Character) := ∀ j k, ∃ x, r x ≠ j ∧ r x ≠ k

structure Block (X : Type) where
  size : ℕ
  port : X → Fin size
  events : ℕ
  edges : ℕ
  side : (Fin events → Bool) → Fin edges → Finset (Fin size)

structure Setting (B : Block X) where
  mix : Fin B.events → ℝ
  spec : Fin B.edges → Spectrum

def chance (x : ℝ) (b : Bool) : ℝ := if b then x else 1-x

def weight {n : ℕ} (p : Fin n → ℝ) (w : Fin n → Bool) := ∏ i, chance (p i) (w i)

def permitted (endpoints : Bool) (x : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧ (endpoints = false → 0 < x ∧ x < 1)

variable {B : Block X}

def Setting.valid (c : Setting B) (D : Law) (endpoints : Bool) :=
  (∀ i, permitted endpoints (c.mix i)) ∧ ∀ e, D.accepts (c.spec e)

def Setting.word (c : Setting B) (w : Fin B.events → Bool) : Signal (Fin B.size) :=
  fun g => ∏ e, factor (B.side w e) (c.spec e) g

def Setting.table (c : Setting B) : Signal (Fin B.size) :=
  fun g => ∑ w, weight c.mix w * c.word w g

def Setting.score (c : Setting B) (r : X → Character) : ℝ := by
  classical
  exact ∑ d : Fin B.size → Character,
    if d ∘ B.port = r then index c.table d else 0

structure Network (X : Type) where
  free : Finset (Finset X)
  proper : ∀ s ∈ free, s.Nonempty
  count : ℕ
  block : Fin count → Block X

abbrev Network.Core (N : Network X) := ∀ i, Setting (N.block i)

def Network.separated (N : Network X) :=
  ∀ i j, i ≠ j → ∃ a b, ∀ x, (N.block i).port x = a ∨ (N.block j).port x = b

def Network.valid (N : Network X) (D : Law) (endpoints : Bool) (c : N.Core) :=
  ∀ i, (c i).valid D endpoints

def Network.score (N : Network X) (c : N.Core) (r : X → Character) :=
  ∑ i, (c i).score r

variable [Fintype X]

def Network.core (N : Network X) (c : N.Core) : Signal X :=
  fun g => ∏ i, (c i).table (groupSum (N.block i).port g)

def Network.mixture (N : Network X) (c : N.Core) (a : Finset X → Spectrum) : Signal X :=
  fun g => (∑ w : ∀ i, Fin (N.block i).events → Bool,
    (∏ i, weight (c i).mix (w i)) *
    ∏ i, (c i).word (w i) (groupSum (N.block i).port g)) *
    ∏ s ∈ N.free, factor s (a s) g

variable [DecidableEq X]

def Network.image (N : Network X) (D : Law) (endpoints : Bool) : Set (Signal X) :=
  {q | ∃ c a, N.valid D endpoints c ∧ D.channels N.free a ∧ q = N.mixture c a}

def Network.explains (N : Network X) (D : Law) (endpoints : Bool) (q : Signal X) :=
  healthy q ∧ ∃ c, N.valid D endpoints c ∧
    (∀ r, r ≠ 0 → outside N.free r → N.score c r = index q r) ∧
    ∀ s ∈ N.free, D.accepts (correction (N.core c) q s)

def Law.boundary (D : Law) : Law := { D with strict := false }

def Law.interior (D : Law) : Law := { D with strict := true }

def Network.additional (N M : Network X) (D : Law) (endpoints : Bool) :=
  (N.image D.boundary endpoints ∩ M.image D.boundary endpoints) \
  (N.image D.interior endpoints ∩ M.image D.interior endpoints)

end
end BoundaryTrees
