module

public import BlobAmplification.Defs

@[expose] public section

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

open Finset

/-- Rows obtained by replacing z with y. -/
def swapRow (q : Finset α) (z y : α) := insert y (q.erase z)

/-- Taxa in one block that fire a rule with missing output z. -/
def emit (T : Table α) (B : Finset (Finset α)) (C q : Finset α) (x z : α) :=
  (C \ q).filter fun y => swapRow q x y ∈ B ∧
    (∃ v ∈ q.erase x, swapRow q v y ∈ B ∨ ({x,y} : Finset α) ∉ T (swapRow q v y)) ∧
    swapRow q z y ∉ B

def fresh (T : Table α) (B blocks : Finset (Finset α)) (q : Finset α) :=
  blocks.biUnion fun C => q.biUnion fun x =>
    (q.erase x).biUnion fun z => (emit T B C q x z).image (swapRow q z)

structure Scan (α : Type*) where
  known : Finset (Finset α)
  done : Finset (Finset α)
  probes : ℕ

def start (seeds : Finset (Finset α)) : Scan α := ⟨seeds,∅,0⟩

def advance (T : Table α) (blocks : Finset (Finset α)) (r : Scan α) (q : Finset α) :
    Scan α :=
  ⟨r.known ∪ fresh T r.known blocks q,insert q r.done,r.probes + q.card * blocks.card⟩

def pending (order : List (Finset α)) (r : Scan α) : Option (Finset α) :=
  order.find? (fun q => decide (q ∈ r.known \ r.done))

def sweep (T : Table α) (blocks : Finset (Finset α)) (order : List (Finset α))
    (r : Scan α) : ℕ → Scan α
  | 0 => r
  | k + 1 => match pending order r with
    | none => r
    | some q => sweep T blocks order (advance T blocks r q) k

def solve (T : Table α) (blocks : Finset (Finset α)) (order : List (Finset α))
    (seeds : Finset (Finset α)) : Scan α :=
  sweep T blocks order (start seeds) ((activeTaxa seeds).card.choose 4)

def Checked (U : Finset α) (T : Table α) (r : Scan α) : Prop :=
  ∀ F ⊆ U, F.card = 5 → ∀ a ∈ F, ∀ b ∈ F, a ≠ b →
    F.erase a ∈ r.done → F.erase b ∈ r.done →
    (∃ c ∈ F, c ≠ a ∧ c ≠ b ∧
      (F.erase c ∈ r.done ∨ ({a,b} : Finset α) ∉ T (F.erase c))) →
    quartets F ⊆ r.known

structure Invariant (U : Finset α) (T : Table α) (seeds blocks : Finset (Finset α))
    (r : Scan α) : Prop where
  valid : r.done ⊆ r.known
  initial : seeds ⊆ r.known
  sound : r.known ⊆ closure U T seeds
  complete : Checked U T r
  count : r.probes = 4 * blocks.card * r.done.card

/-- Output mask for deleting u when q minus x has vertices u,v,t. -/
def word {w : ℕ} (live other u v t cu cv ct : BitVec w) : BitVec w :=
  live &&& other &&& (u ||| cu ||| v ||| cv ||| t ||| ct) &&& (~~~u)

end BlobAmplification
