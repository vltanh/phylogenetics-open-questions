module

public import CoverTransfer.PairDefs

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

/-- One zero demand, followed down the two rails by a one demand. -/
structure Zig where
  port : Bool → Bool → Bool
  pick : Bool → Bool
  label : Bool → Bool

def zigFee (z : Zig) (i : Bool) :=
  move (z.port (z.pick i) i) (z.label i) + move (z.label i) i

def zigPorts (z : Zig) (b : Bool) := [z.port b false,z.port b true]

def zigRail (Z : List Zig) (b : Bool) := Z.flatMap fun z => zigPorts z b

def zigSpine (root : Bool) (gate : Bool → Bool) (Z : List Zig) (b : Bool) :=
  move root (gate b) + path false (gate b :: zigRail Z b) false

def zigScore (root : Bool) (gate : Bool → Bool) (Z : List Zig) :=
  zigSpine root gate Z false + zigSpine root gate Z true +
  (Z.map fun z => zigFee z false + zigFee z true).sum

def zigScores (k : ℕ) :=
  {s | ∃ root gate Z, List.length Z = k ∧ zigScore root gate Z = s}

def opposite : Zig := ⟨fun b _ => b,id,id⟩

def allLeft : Zig := ⟨fun _ _ => false,fun _ => false,id⟩

/-- Replay the equal-continuation union and restriction rules, with a fixed parent order.
Events are listed from the root toward the tips and checked from the bottom upward. -/
inductive Replay : List (Bool × Bool) → Finset Bool → Prop
  | nil : Replay [] {false}
  | unionCase {l S i} (prev : Replay l S) (disjoint : i ∉ S) (live : S.Nonempty) :
      Replay ((i,false)::l) (insert i S)
  | restrictCase {l S i} (prev : Replay l S) (proper : ({i} : Finset Bool) ⊂ S) :
      Replay ((i,false)::l) {i}

def events (Z : List Zig) :=
  Z.flatMap fun z => [(false,z.pick false),(true,z.pick true)]

def leftChoices (Z : List Zig) :=
  ∀ z ∈ Z, z.pick false = false ∧ z.pick true = false

def lpIncoming (x u y c : ℝ) :=
  -1 ≤ c - y - x + u ∧ -1 ≤ c - y + x - u

def lpOrdinary (x u c : ℝ) := x - u ≤ c ∧ u - x ≤ c

def dual36 {S : Type} [Fintype S] (δ : ℝ) (β γ : S → ℝ) :=
  δ - (∑ i, (β i + γ i)) ≤ 0

end
end CoverTransfer
