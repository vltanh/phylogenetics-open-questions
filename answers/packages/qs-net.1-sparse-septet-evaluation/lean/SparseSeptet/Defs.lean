module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SparseSeptet

abbrev Key (α : Type*) := Finset (Finset α)
abbrev CoordKey := Key (Fin 7)
abbrev CycleIndex := Fin 6 × Fin 24

def key {α : Type*} [DecidableEq α] (a b c d e f : α) : Key α :=
  {{a,b,c}, {d,e,f}}

def keySupport {α : Type*} [DecidableEq α] (k : Key α) : Finset α :=
  k.biUnion id

def mapKey {α : Type*} [DecidableEq α] (lab : Fin 7 → α) (k : CoordKey) : Key α :=
  k.image (fun t => t.image lab)

def allSextets : Finset CoordKey :=
  ((Finset.univ : Finset (Fin 7)).powersetCard 3).biUnion fun a =>
    (((Finset.univ : Finset (Fin 7)).powersetCard 3).filter (Disjoint a)).image
      (fun b => {a,b})

def perm3 : Fin 6 → Fin 3 → Fin 7 := ![
  ![0, 1, 2],
  ![0, 2, 1],
  ![1, 0, 2],
  ![1, 2, 0],
  ![2, 0, 1],
  ![2, 1, 0]
]

def perm4 : Fin 24 → Fin 4 → Fin 7 := ![
  ![3, 4, 5, 6],
  ![3, 4, 6, 5],
  ![3, 5, 4, 6],
  ![3, 5, 6, 4],
  ![3, 6, 4, 5],
  ![3, 6, 5, 4],
  ![4, 3, 5, 6],
  ![4, 3, 6, 5],
  ![4, 5, 3, 6],
  ![4, 5, 6, 3],
  ![4, 6, 3, 5],
  ![4, 6, 5, 3],
  ![5, 3, 4, 6],
  ![5, 3, 6, 4],
  ![5, 4, 3, 6],
  ![5, 4, 6, 3],
  ![5, 6, 3, 4],
  ![5, 6, 4, 3],
  ![6, 3, 4, 5],
  ![6, 3, 5, 4],
  ![6, 4, 3, 5],
  ![6, 4, 5, 3],
  ![6, 5, 3, 4],
  ![6, 5, 4, 3]
]

def rowLab (i : CycleIndex) : Fin 7 → Fin 7 :=
  ![perm3 i.1 0, perm3 i.1 1, perm3 i.1 2,
    perm4 i.2 0, perm4 i.2 1, perm4 i.2 2, perm4 i.2 3]

def cycleKeys (lab : Fin 7 → Fin 7) : Finset CoordKey :=
  {key (lab 0) (lab 1) (lab 2) (lab 3) (lab 4) (lab 5),
   key (lab 0) (lab 1) (lab 6) (lab 3) (lab 4) (lab 5),
   key (lab 0) (lab 1) (lab 6) (lab 2) (lab 3) (lab 4),
   key (lab 0) (lab 5) (lab 6) (lab 2) (lab 3) (lab 4),
   key (lab 0) (lab 5) (lab 6) (lab 1) (lab 2) (lab 3),
   key (lab 4) (lab 5) (lab 6) (lab 1) (lab 2) (lab 3),
   key (lab 4) (lab 5) (lab 6) (lab 0) (lab 1) (lab 2)}

def cycleValue (w : CoordKey → ℚ) (lab : Fin 7 → Fin 7) : ℚ :=
  w (key (lab 0) (lab 1) (lab 2) (lab 3) (lab 4) (lab 5)) -
  w (key (lab 0) (lab 1) (lab 6) (lab 3) (lab 4) (lab 5)) +
  w (key (lab 0) (lab 1) (lab 6) (lab 2) (lab 3) (lab 4)) -
  w (key (lab 0) (lab 5) (lab 6) (lab 2) (lab 3) (lab 4)) +
  w (key (lab 0) (lab 5) (lab 6) (lab 1) (lab 2) (lab 3)) -
  w (key (lab 4) (lab 5) (lab 6) (lab 1) (lab 2) (lab 3)) +
  w (key (lab 4) (lab 5) (lab 6) (lab 0) (lab 1) (lab 2))

def rawMinimum (w : CoordKey → ℚ) : ℚ :=
  (Finset.univ : Finset CycleIndex).inf' Finset.univ_nonempty
    (fun i => cycleValue w (rowLab i))

def septetTwice (w : CoordKey → ℚ) : ℚ := max 0 (rawMinimum w)

def candidateSupports {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) : Finset (Finset α) :=
  S.biUnion fun T => (U \ T).image (fun x => insert x T)

def validSupports {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) : Prop :=
  ∀ T ∈ S, T ⊆ U ∧ T.card = 6

def supportedBy {α : Type*} [DecidableEq α]
    (S : Finset (Finset α)) (w : Key α → ℚ) : Prop :=
  ∀ k, keySupport k ∉ S → w k = 0

def owns {α : Type*} [DecidableEq α] (S : Finset (Finset α))
    (rank : Finset α → ℕ) (T Q : Finset α) : Prop :=
  T ∈ S ∧ T ⊆ Q ∧ ∀ R ∈ S, R ⊆ Q → rank T ≤ rank R

def candidateVisits {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) : ℕ :=
  S.sum (fun T => (U \ T).card)

def starKey (i : Fin 4) : CoordKey :=
  {{0,1,2}, ({3,4,5,6} : Finset (Fin 7)).erase ⟨i.val+3, by omega⟩}

def bIndex (x : Fin 7) : Fin 4 := ⟨(x.val - 3) % 4, Nat.mod_lt _ (by decide)⟩

def starWeight (q : Fin 4 → ℚ) (k : CoordKey) : ℚ :=
  ∑ i : Fin 4, if k = starKey i then q i else 0

def pairMinimum (q : Fin 4 → ℚ) : ℚ :=
  min (q 0 + q 1) (min (q 0 + q 2) (min (q 0 + q 3)
    (min (q 1 + q 2) (min (q 1 + q 3) (q 2 + q 3)))))

def exampleQ : Fin 4 → ℚ := ![1,1,1,0]

def dnaColumn (j : Fin 3) : Fin 7 → Fin 3 :=
  fun i => (![![0,0,0], ![0,0,0], ![0,0,0], ![2,1,1],
             ![1,2,1], ![1,1,2], ![1,1,1]] : Fin 7 → Fin 3 → Fin 3) i j

def supportsColumn (p : Fin 7 → Fin 3) (k : CoordKey) : Prop :=
  (∀ A ∈ k, ∀ x ∈ A, ∀ y ∈ A, p x = p y) ∧
  (∀ A ∈ k, ∀ B ∈ k, A ≠ B → ∀ x ∈ A, ∀ y ∈ B, p x ≠ p y)

instance (p : Fin 7 → Fin 3) (k : CoordKey) : Decidable (supportsColumn p k) := by
  unfold supportsColumn
  refine @instDecidableAnd _ _ ?_ ?_
  · refine @Finset.decidableDforallFinset _ k _ (fun A _ => ?_)
    refine @Finset.decidableDforallFinset _ A _ (fun x _ => ?_)
    exact @Finset.decidableDforallFinset _ A _ (fun y _ => inferInstance)
  · refine @Finset.decidableDforallFinset _ k _ (fun A _ => ?_)
    refine @Finset.decidableDforallFinset _ k _ (fun B _ => ?_)
    letI : Decidable (∀ x ∈ A, ∀ y ∈ B, p x ≠ p y) :=
      @Finset.decidableDforallFinset _ A _ (fun x _ =>
        @Finset.decidableDforallFinset _ B _ (fun y _ => inferInstance))
    infer_instance

def dnaWeight (k : CoordKey) : ℚ :=
  if k ∈ allSextets then ∑ j : Fin 3, if supportsColumn (dnaColumn j) k then 1 else 0
  else 0

end SparseSeptet
