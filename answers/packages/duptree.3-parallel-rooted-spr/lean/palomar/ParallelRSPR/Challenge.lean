import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace ParallelRSPRChallenge

noncomputable section

def proper {X : Type*} (a b : Finset X) : Prop :=
  a ⊆ b ∧ a ≠ b

def binaryClades {X : Type*} [Fintype X] [DecidableEq X]
    (clades : Finset (Finset X)) : Prop :=
  Finset.univ ∈ clades ∧ (∀ x : X, {x} ∈ clades) ∧
  (∀ c ∈ clades, c.Nonempty) ∧
  (∀ a ∈ clades, ∀ b ∈ clades, a ⊆ b ∨ b ⊆ a ∨ Disjoint a b) ∧
  ∀ c ∈ clades, 1 < c.card →
    ∃ a ∈ clades, ∃ b ∈ clades, Disjoint a b ∧ a ∪ b = c

def meet {X : Type*} [Fintype X] [DecidableEq X]
    (clades : Finset (Finset X)) (taxa : Finset X) : Finset X := by
  classical
  exact Finset.univ.filter fun x => ∀ c ∈ clades, taxa ⊆ c → x ∈ c

def insideClades {X : Type*} [DecidableEq X] (clades : Finset (Finset X))
    (prune : Finset X) : Finset (Finset X) := by
  classical
  exact clades.filter fun c => c ⊆ prune

def backbone {X : Type*} [DecidableEq X] (clades : Finset (Finset X))
    (prune : Finset X) : Finset (Finset X) := by
  classical
  exact (clades.image fun c => c \ prune).filter Finset.Nonempty

def regraft {X : Type*} [DecidableEq X] (clades : Finset (Finset X))
    (prune target : Finset X) : Finset (Finset X) := by
  classical
  exact insert (prune ∪ target) (insideClades clades prune ∪
    (backbone clades prune).image (fun c => if proper target c then c ∪ prune else c))

def dup {X : Type*} [Fintype X] [DecidableEq X] (C : Finset (Finset X))
    (left right : Finset X) : Prop :=
  meet C (left ∪ right) = meet C left ∨ meet C (left ∪ right) = meet C right

def mixedOutside {X : Type*} [Fintype X] [DecidableEq X]
    (B : Finset (Finset X)) (target a b : Finset X) : Prop :=
  a ⊆ b ∨ b ⊆ a ∨
    ¬∃ side ∈ B, proper side (meet B (a ∪ b)) ∧ a ⊆ side ∧ target ⊆ side

def eventDup {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (Finset X)) (prune target left right : Finset X) : Prop :=
  let A := insideClades C prune
  let B := backbone C prune
  let lA := left ∩ prune
  let rA := right ∩ prune
  let lB := left \ prune
  let rB := right \ prune
  if (lA ∪ rA).Nonempty then
    if (lB ∪ rB).Nonempty then
      if lA.Nonempty then
        if rA.Nonempty then True
        else if lB.Nonempty then mixedOutside B target (meet B lB) (meet B rB)
        else proper target (meet B rB)
      else if rB.Nonempty then mixedOutside B target (meet B rB) (meet B lB)
      else proper target (meet B lB)
    else dup A left right
  else dup B left right

def indicator (p : Prop) : ℤ := by
  classical
  exact if p then 1 else 0

structure Event where
  start : ℕ
  stop : ℕ
  weight : ℤ

def active (event : Event) (j : ℕ) : ℤ :=
  indicator (event.start ≤ j ∧ j < event.stop) * event.weight

def difference (event : Event) (j : ℕ) : ℤ :=
  (indicator (j = event.start) - indicator (j = event.stop)) * event.weight

def preferred {C : Type*} (score : C → ℤ) (rank : C → ℕ) (a b : C) : Prop :=
  score a < score b ∨ (score a = score b ∧ rank a ≤ rank b)

def leastIn {C : Type*} (precedes : C → C → Prop) (set : Finset C) (a : C) : Prop :=
  a ∈ set ∧ ∀ b ∈ set, precedes a b

def equalComponent {T : Type*} (G : SimpleGraph T) (score : T → ℤ)
    (seed : T) : Set T :=
  {v | ∃ path : List T, path.head? = some seed ∧ path.getLast? = some v ∧
    List.IsChain G.Adj path ∧ ∀ x ∈ path, score x = score seed}

end


noncomputable section

/-- Theorem 1, the direct rooted-reconciliation test agrees with the interval cases. -/
theorem duplicationEvent {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (Finset X)) (prune target left right : Finset X)
    (hC : binaryClades C) (hp : prune ∈ C) (hproper : prune ≠ Finset.univ)
    (ht : target ∈ backbone C prune) (hl : left.Nonempty) (hr : right.Nonempty) :
    dup (regraft C prune target) left right ↔ eventDup C prune target left right := by
  sorry

/-- Theorem 1, summing the endpoint updates recovers every cell of a score row. -/
theorem prefixRecoversRow {I : Type*} [Fintype I] (events : I → Event)
    (constant : ℤ) (j : ℕ) (hevents : ∀ i, (events i).start ≤ (events i).stop) :
    constant + (∑ i, active (events i) j) =
      constant + ∑ k ∈ Finset.range (j+1), ∑ i, difference (events i) k := by
  sorry

/-- Theorem 1, the score row is valid with arbitrary integer gene-family scaling. -/
theorem exactWeightedScore {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]
    (C : Finset (Finset X)) (prune target : Finset X)
    (left right : I → Finset X) (weight : I → ℤ)
    (hC : binaryClades C) (hp : prune ∈ C) (hproper : prune ≠ Finset.univ)
    (ht : target ∈ backbone C prune)
    (hl : ∀ i, (left i).Nonempty) (hr : ∀ i, (right i).Nonempty) :
    (∑ i, weight i * indicator (dup (regraft C prune target) (left i) (right i))) =
      (∑ i, weight i * indicator (eventDup C prune target (left i) (right i))) := by
  sorry

/-- Theorem 2, reducing exact worker optima gives the ordered optimum of the sweep. -/
theorem workerMinima {C I : Type*} [DecidableEq C] [Fintype I]
    (candidates : Finset C) (chunks : I → Finset C) (workerBest : I → C)
    (score : C → ℤ) (rank : C → ℕ) (best : C)
    (hcover : ∀ c, c ∈ candidates ↔ ∃ i, c ∈ chunks i)
    (hworker : ∀ i, leastIn (preferred score rank) (chunks i) (workerBest i))
    (hbest : leastIn (preferred score rank) (Finset.univ.image workerBest) best) :
    leastIn (preferred score rank) candidates best := by
  sorry

/-- Theorem 3, complete tied-move collection survives the worker reduction. -/
theorem tiedReduction {C I : Type*} (candidates : Finset C)
    (chunks : I → Finset C) (workerBest : I → C)
    (score : C → ℤ) (rank : C → ℕ) (best : C)
    (hcover : ∀ c, c ∈ candidates ↔ ∃ i, c ∈ chunks i)
    (hworker : ∀ i, leastIn (preferred score rank) (chunks i) (workerBest i))
    (hbest : leastIn (preferred score rank) candidates best) (c : C) :
    (c ∈ candidates ∧ score c = score best) ↔
      ∃ i, c ∈ chunks i ∧ score c = score (workerBest i) ∧
        score (workerBest i) = score best := by
  sorry

/-- Theorem 3, a completed final plateau has no improving edge. -/
theorem plateauCertificate {T : Type*} (G : SimpleGraph T) (score : T → ℤ)
    (seed : T) (seen : Set T) (hseed : seed ∈ seen)
    (hclosed : ∀ x ∈ seen, ∀ y, G.Adj x y → score y = score seed → y ∈ seen)
    (hexamined : ∀ x ∈ seen, ∀ y, G.Adj x y → score seed ≤ score y) :
    ∀ x ∈ equalComponent G score seed, ∀ y, G.Adj x y → score seed ≤ score y := by
  sorry

end

end ParallelRSPRChallenge
