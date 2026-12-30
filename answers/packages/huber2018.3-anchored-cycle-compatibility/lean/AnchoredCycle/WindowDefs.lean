module

public import AnchoredCycle.SearchDefs
public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace AnchoredCycle.Window

open Finset
variable {α : Type*}

section
variable [DecidableEq α]

def support : Qnet α → Finset α
  | .cyclic q => q.support
  | .cut sides => sides.biUnion Prod.fst

def triangle (t : Finset α) : Qnet α → Bool
  | .cyclic _ => true
  | .cut sides => decide (∃ b ∈ sides, b.2 = true ∧ b.1 ⊆ t)

def Consistent (F : Finset (Qnet α)) : Prop :=
  ∀ q ∈ F, ∀ r ∈ F, ∀ t ∈ ((support q ∩ support r).powersetCard 3),
    triangle t q = triangle t r

def Legal (F : Finset (Qnet α)) : Prop := Consistent F ∧ QnetClosed F

def restrictTo (Y : Finset α) (F : Finset (Qnet α)) :=
  F.filter fun q => support q ⊆ Y

def cuts (a b c d : α) : List (Qnet α) :=
  [cutQ a b c d false false, cutQ a b c d false true,
    cutQ a b c d true false, cutQ a b c d true true]

def deck (a b c d : α) : List (Qnet α) :=
  [.cyclic (cycleQ a b c d), .cyclic (cycleQ a c b d), .cyclic (cycleQ a b d c)] ++
  cuts a b c d ++ cuts a c b d ++ cuts a d b c

end

variable [LinearOrder α]

def options (p : Finset α) : List (Qnet α) :=
  match p.sort (· ≤ ·) with
  | [a,b,c,d] => deck a b c d
  | _ => []

def panels (Y : Finset α) : List (Finset α) :=
  ((Y.sort (· ≤ ·)).sublistsLen 4).map List.toFinset

def rows (Y : Finset α) (x : Finset α → Qnet α) :=
  (Y.powersetCard 4).image x

def Complete (U : Finset α) (x : Finset α → Qnet α) : Prop :=
  (∀ p ∈ U.powersetCard 4, x p ∈ options p) ∧ Legal (rows U x)

def Covers (U : Finset α) (t : Search.Plan (Finset α)) : Prop :=
  (∀ Y ∈ Search.labels t, Y ⊆ U ∧ Y.card ≤ 5) ∧
    ∀ Y ⊆ U, Y.card ≤ 5 → ∃ Z ∈ Search.labels t, Y ⊆ Z

def Choice (F : Finset (Qnet α)) (p : Finset α) : List (Qnet α) :=
  (options p).filter fun q => ∀ r ∈ F, support r = p → r = q

def Valid (U : Finset α) (F : Finset (Qnet α)) : Prop :=
  ∀ q ∈ F, support q ∈ U.powersetCard 4

def Extends (U : Finset α) (F : Finset (Qnet α)) (x : Finset α → Qnet α) : Prop :=
  Complete U x ∧ F ⊆ rows U x

def Possible (U : Finset α) (F : Finset (Qnet α)) : Prop :=
  ∃ x, Extends U F x

def Forced (U : Finset α) (F : Finset (Qnet α)) (q : Qnet α) : Prop :=
  ∀ x, Extends U F x → q ∈ rows U x

set_option synthInstance.maxSize 1024 in
instance legalDecidable [Fintype α] (F : Finset (Qnet α)) : Decidable (Legal F) := by
  unfold Legal Consistent QnetClosed
  infer_instance

variable [Fintype α]

def test (Y : Finset α) (x : Finset α → Qnet α) : Bool := decide (Legal (rows Y x))

def run (t : Search.Plan (Finset α)) (F : Finset (Qnet α)) : Bool :=
  Search.solve panels test (Choice F) t ∅ (fun _ => .cut ∅)

def mandatory (t : Search.Plan (Finset α)) (F : Finset (Qnet α)) (q : Qnet α) : Bool :=
  !Search.solve panels test (fun p => (Choice F p).filter (· != q)) t ∅ (fun _ => .cut ∅)

end AnchoredCycle.Window
