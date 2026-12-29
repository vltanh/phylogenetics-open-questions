module

public import TripletPareto.AnchorData

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

abbrev Label (r : Nat) := Fin 5 ⊕ Fin r
abbrev Request (r : Nat) := Label r × Label r × Label r

def cladeList : Tree → List Mask
  | .empty => []
  | .leaf a => [singleton a]
  | .fork l r => leaves (.fork l r) :: (cladeList l ++ cladeList r)

def examples := inputA :: inputB :: inputC :: [witness]

def Separates (M : Mask) (q : Triple) :=
  has M q.1 = true ∧ has M q.2.1 = true ∧ has M q.2.2 = false

instance (M : Mask) (q : Triple) : Decidable (Separates M q) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

variable {r : Nat}

def labels (r : Nat) : List (Label r) :=
  ((List.finRange 5).map Sum.inl) ++ ((List.finRange r).map Sum.inr)

def original (x : Fin 5) : Taxon := ⟨x.val,by omega⟩

def forget : Label r → Taxon
  | .inl x => original x
  | .inr _ => 5

def sectionAt (i : Fin r) (x : Taxon) : Label r :=
  if h : x.val < 5 then .inl ⟨x.val,h⟩ else .inr i

def cloneBlock (j : Fin r) : Cluster (Label r)
  | .inl _ => False
  | .inr i => i ≤ j

def bundle (r : Nat) (M : Mask) : Cluster (Label r) :=
  fun x => has M (forget x) = true

def grown (r : Nat) (t : Tree) : Family (Label r) := fun C =>
  (∃ M ∈ cladeList t, C = bundle r M) ∨ ∃ j, C = cloneBlock j

def growProfile (r : Nat) := profile.map (grown r)

def extra (r : Nat) : List (Request r) :=
  (List.finRange r).flatMap fun i =>
    ((List.finRange r).filter fun j => decide (i < j)).flatMap fun j =>
      ((List.finRange 5).map fun x => (Sum.inr i,Sum.inr j,Sum.inl x)) ++
      (((List.finRange r).filter fun k => decide (j < k)).map fun k => (Sum.inr i,Sum.inr j,Sum.inr k))

def recorded (H : Family (Label r)) (q : Request r) := Shows H q.1 q.2.1 q.2.2

def core (H : Family (Label r)) (i : Fin r) :=
  gain coreRows (projected H (sectionAt i))

def anchor (H : Family (Label r)) (i : Fin r) :=
  gain pivotRows (projected H (sectionAt i))

def preserved (H : Family (Label r)) :=
  ((extra r).filter fun q => decide (recorded H q)).length

def liftedScore (i : Fin r) (H : Family (Label r)) :=
  core H i + ((List.finRange r).map (anchor H)).sum + 3 * preserved H

def optimumValue (r : Nat) := 36 + 20*(r-1) + 3*(extra r).length

def assign (i : Fin r) (q : Triple) : Request r :=
  (sectionAt i q.1,sectionAt i q.2.1,sectionAt i q.2.2)

def occurrences (q : Request r) :=
  ((growProfile r).map fun H => if recorded H q then 1 else 0).sum

def award (H : Family (Label r)) (q : Request r) :=
  occurrences q * if recorded H q then 1 else 0

def blockValue (i : Fin r) (H : Family (Label r)) (p : Triple → Bool) :=
  ((validTriples.filter p).map fun q => award H (assign i q)).sum

def actualScore (i : Fin r) (H : Family (Label r)) :=
  blockValue i H (fun q => !(anchored q)) +
  ((List.finRange r).map fun j => blockValue j H anchored).sum +
  ((extra r).map (award H)).sum

def Maximizes (i : Fin r) (H : Family (Label r)) :=
  Laminar H ∧ ∀ K, Laminar K → actualScore i K ≤ actualScore i H

def strictConsensus (i : Fin r) : Family (Label r) :=
  fun C => ∀ H, Maximizes i H → H C

def keeps (H : Family (Label r)) := Shows H (.inl 0) (.inl 1) (.inl 2)
def opposes (H : Family (Label r)) := Shows H (.inl 0) (.inl 2) (.inl 1)

def pocket (r : Nat) : Cluster (Label r)
  | .inl x => x = 0
  | .inr _ => True

def front (r : Nat) : Cluster (Label r)
  | .inl x => x = 0 ∨ x = 2 ∨ x = 4
  | .inr _ => True

def leftPair (r : Nat) : Cluster (Label r)
  | .inl x => x = 2 ∨ x = 4
  | .inr _ => False

def rightPair (r : Nat) : Cluster (Label r)
  | .inl x => x = 1 ∨ x = 3
  | .inr _ => False

end
end TripletPareto
