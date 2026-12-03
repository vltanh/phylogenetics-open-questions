module

public import Mathlib

@[expose] public section

namespace TransferObservations

open scoped BigOperators

section Splits

variable {α : Type*} [DecidableEq α] [Fintype α]

abbrev Split (α : Type*) := Finset α
abbrev Distance (α : Type*) := α → α → ℝ

def Valid (anchor : α) (A : Split α) : Prop :=
  A.Nonempty ∧ anchor ∉ A

def Crosses (A B : Split α) : Prop :=
  (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty

def Internal (A : Split α) : Prop :=
  2 ≤ A.card ∧ 2 ≤ (Finset.univ \ A).card

structure SplitTree (anchor : α) where
  edges : Finset (Split α)
  weight : Split α → ℝ
  valid : ∀ A ∈ edges, Valid anchor A
  positive : ∀ A ∈ edges, 0 < weight A
  compatible : ∀ A ∈ edges, ∀ B ∈ edges, ¬ Crosses A B
  maximal : ∀ A, Valid anchor A → (∀ B ∈ edges, ¬ Crosses A B) → A ∈ edges

noncomputable def treeDistance {anchor : α} (T : SplitTree anchor) : Distance α :=
  fun x y => ∑ a ∈ T.edges, if (x ∈ a ↔ y ∈ a) then 0 else T.weight a

def Across (A : Split α) : Finset ((α × α) × (α × α)) :=
  let B := Finset.univ \ A
  ((A.product A).product (B.product B)).filter
    (fun q => q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2)

noncomputable def contrast (D : Distance α) (q : (α × α) × (α × α)) : ℝ :=
  let ((a, c), (b, d)) := q
  (max (D a b + D c d) (D a d + D c b) - (D a c + D b d)) / 2

noncomputable def index (D : Distance α) (A : Split α) : ℝ :=
  sInf (contrast D '' (↑(Across A) : Set ((α × α) × (α × α))))

noncomputable def retain (D : Distance α) (ξ : ℝ) (candidates : Finset (Split α)) :
    Finset (Split α) := by
  classical
  exact candidates.filter (fun A => Internal A ∧ 2 * ξ < index D A)

end Splits

abbrev Taxon := Fin 4
abbrev Quartet := Fin 3

inductive Gene where
  | leaf : Taxon → Gene
  | join : Gene → Gene → Gene

def labels : Gene → Finset Taxon
  | .leaf a => {a}
  | .join l r => labels l ∪ labels r

def clades : Gene → Finset (Finset Taxon)
  | .leaf a => {{a}}
  | .join l r => insert (labels (.join l r)) (clades l ∪ clades r)

def pairGroup (p : Finset Taxon) : Quartet :=
  if p = {0, 1} ∨ p = {2, 3} then 0
  else if p = {0, 2} ∨ p = {1, 3} then 1 else 2

def merge : Option Gene → Option Gene → Option Gene
  | none, g => g
  | g, none => g
  | some a, some b => some (.join a b)

def applyTransfer (locations : Taxon → Option Gene) (event : Taxon × Taxon) :
    Taxon → Option Gene :=
  fun x => if x = event.1 then merge (locations event.1) (locations event.2)
    else if x = event.2 then none else locations x

def terminalOutput (verticalSplit : Quartet) (history : List (Taxon × Taxon)) :
    Option Gene :=
  let slots := history.foldl applyTransfer (fun a => some (.leaf a))
  if verticalSplit = 0 then merge (merge (slots 0) (slots 1)) (merge (slots 2) (slots 3))
  else if verticalSplit = 1 then merge (merge (slots 0) (slots 2)) (merge (slots 1) (slots 3))
  else merge (merge (slots 0) (slots 3)) (merge (slots 1) (slots 2))

def displayed (T : Gene) (i : Quartet) : Prop :=
  ∃ A ∈ clades T, A.card = 2 ∧ pairGroup A = i

def ProbVec (p : Quartet → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

noncomputable def quartetMix (noEvent : ℝ) (i : Quartet) (g : Quartet → ℝ) :
    Quartet → ℝ :=
  fun j => (if j = i then noEvent else 0) + (1 - noEvent) * g j

noncomputable def jcDistance (p : ℝ) : ℝ := -(3 / 4) * Real.log (1 - (4/3) * p)

end TransferObservations
