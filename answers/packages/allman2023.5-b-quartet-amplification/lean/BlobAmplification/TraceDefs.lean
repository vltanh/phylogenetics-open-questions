module

public import BlobAmplification.ScanDefs

@[expose] public section

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

open Finset

def reportCost (T : Table α) (blocks B : Finset (Finset α)) (q : Finset α) :=
  ∑ x ∈ q, ∑ z ∈ q.erase x,
    (blocks.biUnion fun C => (emit T B C q x z).image (swapRow q z)).card

def finish (T : Table α) (blocks : Finset (Finset α)) (r : Scan α)
    (l : List (Finset α)) := l.foldl (advance T blocks) r

def traceCost (T : Table α) (blocks : Finset (Finset α)) (r : Scan α) :
    List (Finset α) → ℕ
  | [] => 0
  | q::l => reportCost T blocks r.known q + traceCost T blocks (advance T blocks r q) l

def Legal (T : Table α) (blocks : Finset (Finset α)) (r : Scan α) :
    List (Finset α) → Prop
  | [] => r.done = r.known
  | q::l => q ∈ r.known \ r.done ∧ Legal T blocks (advance T blocks r q) l

end BlobAmplification
