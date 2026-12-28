module

public import Mathlib

@[expose] public section

namespace DisagreementLift

open scoped BigOperators

abbrev Dissimilarity (α : Type*) := α → α → ℝ
abbrev SplitSides (α : Type*) := Finset (Finset α)

def symmetricZero {α : Type*} (D : Dissimilarity α) : Prop :=
  (∀ i, D i i = 0) ∧ ∀ i j, D i j = D j i

def strictMetric {α : Type*} (D : Dissimilarity α) : Prop :=
  symmetricZero D ∧ (∀ i j, i ≠ j → 0 < D i j) ∧
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k → D i k < D i j + D j k

structure Tree (α : Type*) (v : ℕ) where
  root : Fin v
  parent : Fin v → Fin v
  leaf : α ↪ Fin v

def Tree.adj {α : Type*} {v : ℕ} (T : Tree α v) (a b : Fin v) : Prop :=
  a ≠ b ∧ (T.parent a = b ∨ T.parent b = a)

noncomputable def Tree.degree {α : Type*} {v : ℕ} (T : Tree α v) (u : Fin v) : ℕ := by
  classical
  exact (Finset.univ.filter (T.adj u)).card

def Tree.isBinary {α : Type*} {v : ℕ} (T : Tree α v) : Prop :=
  T.parent T.root = T.root ∧
  (∀ u, ∃ j : ℕ, (T.parent^[j]) u = T.root) ∧
  (∀ u, T.degree u = 1 ↔ u ∈ Set.range T.leaf) ∧
  ∀ u, u ∉ Set.range T.leaf → T.degree u = 3

def adjacentChain {V : Type*} (adj : V → V → Prop) : List V → Prop
  | a :: b :: xs => adj a b ∧ adjacentChain adj (b :: xs)
  | _ => True

noncomputable def Tree.pathLength {α : Type*} {v : ℕ} (T : Tree α v) (a b : Fin v) : ℕ :=
  sInf {d | ∃ path : List (Fin v), path.head? = some a ∧ path.getLast? = some b ∧
    adjacentChain T.adj path ∧ d = path.length-1}

noncomputable def Tree.sides {α : Type*} [Fintype α] [DecidableEq α] {v : ℕ}
    (T : Tree α v) : SplitSides α := by
  classical
  exact (Finset.univ.erase T.root).biUnion fun u =>
    let A := Finset.univ.filter fun a => ∃ j : ℕ, (T.parent^[j]) (T.leaf a) = u
    let B := Finset.univ \ A
    if 2 ≤ A.card ∧ 2 ≤ B.card then {A,B} else ∅

noncomputable def bmeScore {α : Type*} [Fintype α] [DecidableEq α] {v : ℕ}
    (D : Dissimilarity α) (T : Tree α v) : ℝ :=
  (∑ a, ∑ b, if a = b then 0 else
    D a b / (2 : ℝ)^(T.pathLength (T.leaf a) (T.leaf b)-1)) / 2

def uniqueBME {α : Type*} [Fintype α] [DecidableEq α] (D : Dissimilarity α)
    (C : SplitSides α) : Prop :=
  ∃ (v : ℕ) (T : Tree α v), T.isBinary ∧ T.sides = C ∧
    ∀ (w : ℕ) (U : Tree α w), U.isBinary → U.sides ≠ C → bmeScore D T < bmeScore D U

structure NJState (α : Type*) where
  active : SplitSides α
  recorded : SplitSides α
  distance : Dissimilarity (Finset α)

noncomputable def start {α : Type*} [Fintype α] [DecidableEq α] (D : Dissimilarity α) : NJState α where
  active := Finset.univ.image fun a => {a}
  recorded := ∅
  distance := fun A B => ∑ a ∈ A, ∑ b ∈ B, D a b

noncomputable def qAt {α : Type*} (s : NJState α) (N : ℕ) (A B : Finset α) : ℝ :=
  ((N : ℝ) - 2) * s.distance A B - (∑ U ∈ s.active, s.distance A U) -
    (∑ U ∈ s.active, s.distance B U)

noncomputable def merge {α : Type*} [DecidableEq α] (s : NJState α) (A B : Finset α)
    (useGauge : Bool) : NJState α :=
  let C := A ∪ B
  let correction := if useGauge then 0 else s.distance A B
  let r := fun U => (s.distance A U + s.distance B U - correction) / 2
  { active := insert C ((s.active.erase A).erase B)
    recorded := insert C s.recorded
    distance := fun U V => if U = V then 0 else if U = C then r V
      else if V = C then r U else s.distance U V }

def NJStep {α : Type*} [DecidableEq α] (s t : NJState α) : Prop :=
  3 < s.active.card ∧ ∃ A ∈ s.active, ∃ B ∈ s.active, A ≠ B ∧
    (∀ U ∈ s.active, ∀ V ∈ s.active, U ≠ V → qAt s s.active.card A B ≤ qAt s s.active.card U V) ∧
    t = merge s A B false

noncomputable def completeSides {α : Type*} [Fintype α] [DecidableEq α]
    (C : SplitSides α) : SplitSides α :=
  C.biUnion fun A => if 2 ≤ A.card ∧ 2 ≤ (Finset.univ \ A).card then {A, Finset.univ \ A} else ∅

def njProduces {α : Type*} [Fintype α] [DecidableEq α] (D : Dissimilarity α) (C : SplitSides α) : Prop :=
  ∃ last, Relation.ReflTransGen NJStep (start D) last ∧ last.active.card = 3 ∧
    completeSides last.recorded = C

def stableNJ {α : Type*} [Fintype α] [DecidableEq α] (D : Dissimilarity α) (C : SplitSides α) : Prop :=
  ∃ ε > (0 : ℝ), ∀ E : Dissimilarity α, symmetricZero E → (∀ a b, |E a b - D a b| < ε) →
    njProduces E C ∧ ∀ C', njProduces E C' → C' = C

def fullRF {α : Type*} [DecidableEq α] (A B : SplitSides α) : ℕ :=
  ((A \ B).card + (B \ A).card) / 2

noncomputable def cut {α : Type*} [DecidableEq α] (A : Finset α) : Dissimilarity α :=
  fun i j => if (i ∈ A ∧ j ∉ A) ∨ (i ∉ A ∧ j ∈ A) then 1 else 0

noncomputable def blockData : Dissimilarity (Fin 7) :=
  ![![0,61,85,16,95,23,37], ![61,0,29,23,43,53,53], ![85,29,0,19,75,95,89],
    ![16,23,19,0,72,20,100], ![95,43,75,72,0,32,51], ![23,53,95,20,32,0,34],
    ![37,53,89,100,51,34,0]]

noncomputable def anchorData : Dissimilarity (Fin 8) := fun i j =>
  if a : i.val < 7 then if b : j.val < 7 then blockData ⟨i.val,a⟩ ⟨j.val,b⟩ else 0 else 0

def mask (n code : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => code.testBit i.val

def blockBME : Finset ℕ := {12,14,65,97,113}
def blockNJ : Finset ℕ := {6,9,41,80,121}

noncomputable def schedule : List (Finset (Fin 7) × Finset (Fin 7)) :=
  [(mask 7 1,mask 7 8), (mask 7 32,mask 7 9), (mask 7 2,mask 7 4),
   (mask 7 16,mask 7 64), (mask 7 41,mask 7 80), (mask 7 6,mask 7 121)]

noncomputable def blockStates : List (NJState (Fin 7)) :=
  schedule.scanl (fun s p => merge s p.1 p.2 true) (start blockData)

abbrev Lifted {r : ℕ} (S : Finset (Fin r)) :=
  {x : Fin r × Fin 7 // x.1 ∈ S ∨ x.2 = 0}

noncomputable def liftData {r : ℕ} (D : Dissimilarity (Fin r)) (S : Finset (Fin r)) :
    Dissimilarity (Lifted S) :=
  let M := sSup (insert 100 (Set.range fun p : Fin r × Fin r => D p.1 p.2))
  let K := ((r + 6*S.card + 4 : ℕ) : ℝ) * M
  fun a b => if a.val.1 = b.val.1 then blockData a.val.2 b.val.2 else D a.val.1 b.val.1 + 2*K

noncomputable def graftSides {r : ℕ} (S : Finset (Fin r))
    (C : SplitSides (Fin r)) (codes : Finset ℕ) : SplitSides (Lifted S) :=
  completeSides ((C.image fun A => Finset.univ.filter fun a : Lifted S => a.val.1 ∈ A) ∪
    S.biUnion fun i => (insert 127 codes).image fun b =>
      Finset.univ.filter fun a : Lifted S => a.val.1 = i ∧ b.testBit a.val.2.val)

end DisagreementLift
