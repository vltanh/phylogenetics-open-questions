import Mathlib
open scoped BigOperators

/-! Shared definitions for the small-block alignment note. -/
namespace BlockSeeds

abbrev Alignment (α : Type) (n : ℕ) := List (Fin n → Option α)
abbrev Words (α : Type) (n : ℕ) := Fin n → List α
abbrev Cost (α : Type) := Option α → Option α → ℚ
abbrev Bag (n : ℕ) := Finset (Fin n)
abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def IsMetric {α : Type} (d : Cost α) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, 0 ≤ d x y) ∧
  (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z) ∧
  (∀ x y, d x y = 0 → x = y)

def residues {α : Type} {n : ℕ} (A : Alignment α n) (i : Fin n) : List α :=
  A.filterMap fun col => col i

def LegalOn {α : Type} {n : ℕ} (S : Words α n) (B : Bag n)
    (A : Alignment α n) : Prop :=
  ∀ i ∈ B, residues A i = S i

def Legal {α : Type} {n : ℕ} (S : Words α n) (A : Alignment α n) : Prop :=
  ∀ i, residues A i = S i

noncomputable def project {α : Type} {n : ℕ} (B : Bag n) (A : Alignment α n) :
    Alignment α n :=
  (A.filter fun col => B.toList.any fun i => (col i).isSome).map
    fun col i => if i ∈ B then col i else none

def pairCost {α : Type} {n : ℕ} (d : Cost α) (A : Alignment α n)
    (i j : Fin n) : ℚ :=
  (A.map fun col => d (col i) (col j)).sum

def legCost {α : Type} {n : ℕ} (d : Cost α) (A : Alignment α n)
    (p : Pair n) : ℚ :=
  pairCost d A p.1.1 p.1.2

def SP {α : Type} {n : ℕ} (d : Cost α) (A : Alignment α n) : ℚ :=
  ∑ p : Pair n, legCost d A p

def PairsIn {n : ℕ} (B : Bag n) : Finset (Pair n) :=
  Finset.univ.filter fun p => p.1.1 ∈ B ∧ p.1.2 ∈ B

def weightedSP {α : Type} {n : ℕ} (d : Cost α) (B : Bag n)
    (weight : Pair n → ℕ) (A : Alignment α n) : ℚ :=
  ∑ p ∈ PairsIn B, (weight p : ℚ) * legCost d A p

/-- The rooted attachment order of a bag forest. A zero-row overlap starts a component. -/
def AttachmentOrder {n : ℕ} : List (Bag n) → Bag n → Prop
  | [], _ => True
  | B :: remaining, seen =>
      (B ∩ seen).card ≤ 1 ∧ AttachmentOrder remaining (seen ∪ B)

def covered {n : ℕ} (bags : List (Bag n)) : Bag n :=
  bags.foldr (· ∪ ·) ∅

/-- An incidence-tree route gives a bag index and an unordered pair for each leg. -/
abbrev Leg (m n : ℕ) := Fin m × Pair n
abbrev Routes (m n : ℕ) := Pair n → List (Leg m n)

def Walk {m n : ℕ} : Fin n → List (Leg m n) → Fin n → Prop
  | i, [], j => i = j
  | i, (_, p) :: rest, j =>
    (i = p.1.1 ∧ Walk p.1.2 rest j) ∨ (i = p.1.2 ∧ Walk p.1.1 rest j)

def ValidRoutes {m n : ℕ} (bags : Fin m → Bag n) (routes : Routes m n) : Prop :=
  ∀ p, Walk p.1.1 (routes p) p.1.2 ∧
    ∀ step ∈ routes p, step.2 ∈ PairsIn (bags step.1)

def RouteWeights {m n : ℕ} (routes : Routes m n) (b : Fin m) (p : Pair n) : ℕ :=
  ∑ q : Pair n, (routes q).count (b, p)

def routedSP {α : Type} {m n : ℕ} (d : Cost α) (bags : Fin m → Bag n)
    (weight : Fin m → Pair n → ℕ) (A : Alignment α n) : ℚ :=
  ∑ b : Fin m, weightedSP d (bags b) (weight b) A

/-- Sides of a bag partition all rows. Their product counts crossing endpoint pairs. -/
def crossPairs {n : ℕ} (left right : Bag n) : Finset (Pair n) :=
  Finset.univ.filter fun p =>
    (p.1.1 ∈ left ∧ p.1.2 ∈ right) ∨ (p.1.1 ∈ right ∧ p.1.2 ∈ left)

def gapBaseline {α : Type} {n : ℕ} (d : Cost α) (S : Words α n) (p : Pair n) : ℚ :=
  ((S p.1.1).map fun x => d (some x) none).sum +
  ((S p.1.2).map fun x => d (some x) none).sum

def Interacts {α : Type} {n : ℕ} (d : Cost α) (S : Words α n) (p : Pair n) : Prop :=
  ∃ x ∈ S p.1.1, ∃ y ∈ S p.1.2, d (some x) (some y) <
    d (some x) none + d (some y) none

def IsMin {α : Type} {n : ℕ} (P : Alignment α n → Prop)
    (f : Alignment α n → ℚ) (A : Alignment α n) : Prop :=
  P A ∧ ∀ B, P B → f A ≤ f B

/-- Possible starting vertices for a last interval ending at b. -/
def Preds (r b : ℕ) : List ℕ :=
  (List.range b).filter fun a => b - a < r

/-- Table enumerating partitions in reverse interval order. -/
def partitionTable (r : ℕ) : ℕ → List (List (List (ℕ × ℕ)))
  | 0 => [[[]]]
  | b + 1 =>
      let prior := partitionTable r b
      let next := (Preds r (b + 1)).flatMap fun a =>
        ((prior[a]?).getD []).map fun part => (a, b + 1) :: part
      prior ++ [next]

def Partitions (r b : ℕ) : List (List (ℕ × ℕ)) :=
  (partitionTable r b)[b]?.getD []

def IntervalCost (U : ℕ → ℕ → ℚ) (part : List (ℕ × ℕ)) : ℚ :=
  (part.map fun (a, b) => U a b).sum

def pathTable (U : ℕ → ℕ → ℚ) (r : ℕ) : ℕ → List ℚ
  | 0 => [0]
  | b + 1 =>
      let prior := pathTable U r b
      let candidates := (Preds r (b + 1)).map fun a =>
        (prior[a]?).getD 0 + U a (b + 1)
      prior ++ [candidates.min?.getD 0]

def pathDP (U : ℕ → ℕ → ℚ) (r b : ℕ) : ℚ :=
  (pathTable U r b)[b]?.getD 0

abbrev WitnessLetter := Fin 3 × Fin 2 × Fin 3

def moduleWord (h : ℕ) (bag : Fin 3) (moduleId : Fin 2) (slot : Fin 3) :
    List WitnessLetter :=
  let a : WitnessLetter := (bag, moduleId, 0)
  let b : WitnessLetter := (bag, moduleId, 1)
  let c : WitnessLetter := (bag, moduleId, 2)
  let ra := List.replicate (if moduleId = 0 then h else 1) a
  let rb := List.replicate (if moduleId = 0 then 1 else h) b
  let rc := List.replicate h c
  if slot = 0 then ra ++ rb else if slot = 1 then rb ++ rc else rc ++ ra

def witnessBags (b : Fin 3) : Bag 7 :=
  if b = 0 then {0, 1, 2} else if b = 1 then {2, 3, 4} else {4, 5, 6}

def witnessWords (h : ℕ) (i : Fin 7) : List WitnessLetter :=
  (List.finRange 3).flatMap fun b =>
    if hb : 2 * b.val ≤ i.val ∧ i.val ≤ 2 * b.val + 2 then
      let slot : Fin 3 := ⟨i.val - 2 * b.val, by omega⟩
      moduleWord h b 0 slot ++ moduleWord h b 1 slot
    else []

def indelMetric (x y : Option WitnessLetter) : ℚ :=
  if x = y then 0 else if x.isNone || y.isNone then 1 else 2

def witnessSide (b : Fin 3) (i : Fin 7) : ℕ :=
  if b = 0 ∧ i = 2 then 5
  else if b = 1 ∧ (i = 2 ∨ i = 4) then 3
  else if b = 2 ∧ i = 4 then 5
  else 1

def witnessWeight (b : Fin 3) (p : Pair 7) : ℕ :=
  witnessSide b p.1.1 * witnessSide b p.1.2

def SpokeOptimal {α : Type} {n : ℕ} (S : Words α n) (d : Cost α)
    (A : Alignment α n) (center : Fin n) : Prop :=
  ∀ j, j ≠ center →
    IsMin (LegalOn S {center, j}) (fun B => pairCost d B center j) A

def retain {α : Type} {n : ℕ} (d : Cost α) (seed : Alignment α n)
    (visited : List (Alignment α n)) : Alignment α n :=
  visited.foldl (fun best next => if SP d next < SP d best then next else best) seed

end BlockSeeds
