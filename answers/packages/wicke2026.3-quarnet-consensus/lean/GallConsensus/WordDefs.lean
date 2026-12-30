module

public import GallConsensus.Defs

@[expose] public section

namespace GallConsensus
open Finset

abbrev OrderTable (k : ℕ) := Fin k → Fin k → Bool

def StrictTotal {k : ℕ} (o : OrderTable k) : Prop :=
  (∀ i, o i i = false) ∧
  (∀ i j k, o i j = true → o j k = true → o i k = true) ∧
  (∀ i j, i ≠ j → o i j = true ∨ o j i = true)

instance strictTotalDecidable {k : ℕ} (o : OrderTable k) : Decidable (StrictTotal o) := by
  unfold StrictTotal
  infer_instance

def predSet {k : ℕ} (o : OrderTable k) (i : Fin k) : Finset (Fin k) :=
  univ.filter (fun j => o j i = true)

def cycleCode (o : OrderTable 3) : Finset (Fin 3) :=
  univ.filter (fun i => (predSet o i).card = 1)

def pairPartition (A : Finset (Fin 4)) : Finset (Finset (Fin 4)) := {A, univ \ A}

def treeCode (o : OrderTable 4) : Finset (Finset (Fin 4)) :=
  pairPartition (univ.filter (fun i => (predSet o i).card < 2))

def cycleCharge (S : Finset (Fin 3)) (i target : Fin 3) : ℕ :=
  if S.card = 1 then loss ({i} : Finset (Fin 3)) {target} else 0

def treeCharge (S : Finset (Fin 4)) (i : Fin 4) (target : Finset (Fin 4)) : ℕ :=
  if S.card = 1 then loss (pairPartition (insert i S)) (pairPartition target) else 0

def rankOrder {k : ℕ} (r : Fin k → ℕ) : OrderTable k := fun i j => decide (r i < r j)

/-- The second retained ordinary port is opposite the hybrid. -/
def normalizedCycleWord (word : List (Fin 3)) : Finset (Fin 3) :=
  (word.drop 1 |>.take 1).toFinset

/-- Deleting an unsampled degree-two hybrid opens the cycle into a path.
The first two and last two retained ports are its quartet split. -/
def normalizedPathWord (word : List (Fin 4)) : Finset (Finset (Fin 4)) :=
  {(word.take 2).toFinset, (word.drop 2).toFinset}

/-- A reduced word retains the common restriction whenever a port repeats. -/
inductive ReducedQuarnet (Fixed : Type*)
  | fixed (q : Fixed)
  | cycle (opposite : Finset (Fin 3))
  | tree (split : Finset (Finset (Fin 4)))
  deriving DecidableEq

inductive PrunedGall (Fixed : Type*)
  | repeatedPort (q : Fixed)
  | hybridFourPorts (o : OrderTable 3)
  | ordinaryFourPorts (o : OrderTable 4)

/-- Reduce after deleting absent ports and contracting short cycles. -/
def tfReduce {Fixed : Type*} : PrunedGall Fixed → ReducedQuarnet Fixed
  | .repeatedPort q => .fixed q
  | .hybridFourPorts o => .cycle (cycleCode o)
  | .ordinaryFourPorts o => .tree (treeCode o)

variable {α : Type*} [DecidableEq α]

inductive Row (α : Type*)
  | cycle (ports : Fin 3 ↪ α) (target : Fin 3) (weight : ℕ)
  | tree (ports : Fin 4 ↪ α) (target : Finset (Fin 4))
      (targetCard : target.card = 2) (weight : ℕ)

def rowMask {k : ℕ} (ports : Fin k ↪ α) (S : Finset α) : Finset (Fin k) :=
  univ.filter (fun i => ports i ∈ S)

def rowOrder {k : ℕ} (ports : Fin k ↪ α) (xs : List α) : OrderTable k :=
  rankOrder (fun i => xs.idxOf (ports i))

def rowStep : Row α → Finset α → α → ℕ
  | .cycle p t w, S, x => w * ∑ i : Fin 3, if x = p i then cycleCharge (rowMask p S) i t else 0
  | .tree p t _ w, S, x => w * ∑ i : Fin 4, if x = p i then treeCharge (rowMask p S) i t else 0

def rowCost : Row α → List α → ℕ
  | .cycle p t w, xs => w * loss (cycleCode (rowOrder p xs)) {t}
  | .tree p t _ w, xs => w * loss (treeCode (rowOrder p xs)) (pairPartition t)

def Row.In (r : Row α) (U : Finset α) : Prop :=
  match r with
  | .cycle p _ _ => ∀ i, p i ∈ U
  | .tree p _ _ _ => ∀ i, p i ∈ U

def gallStep (rows : List (Row α)) (S : Finset α) (x : α) : ℕ :=
  (rows.map (fun r => rowStep r S x)).sum

def gallCost (rows : List (Row α)) (xs : List α) : ℕ :=
  (rows.map (fun r => rowCost r xs)).sum

end GallConsensus
