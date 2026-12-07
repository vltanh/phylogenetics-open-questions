module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace SimilarityMNJ

abbrev Taxon (n : ℕ) := Fin n
abbrev Matrix (n : ℕ) := Taxon n → Taxon n → ℚ
abbrev Side (n : ℕ) := Finset (Taxon n)
abbrev Family (n : ℕ) := Finset (Side n)

inductive Node (n : ℕ)
  | tip : Taxon n → Node n
  | join : Node n → Node n → Node n
  deriving DecidableEq

namespace Node

def leaves {n : ℕ} : Node n → Side n
  | .tip x => {x}
  | .join a b => a.leaves ∪ b.leaves

def wellFormed {n : ℕ} : Node n → Prop
  | .tip _ => True
  | .join a b => a.wellFormed ∧ b.wellFormed ∧ Disjoint a.leaves b.leaves

def formed {n : ℕ} : Node n → Finset (Node n)
  | .tip _ => ∅
  | .join a b => insert (.join a b) (a.formed ∪ b.formed)

def weight {n : ℕ} : Node n → Taxon n → ℚ
  | .tip x, y => if x = y then 1 else 0
  | .join a b, y => (a.weight y + b.weight y) / 2

end Node

abbrev Forest (n : ℕ) := Finset (Node n)

def validForest {n : ℕ} (roots : Forest n) : Prop :=
  (∀ a ∈ roots, a.wellFormed) ∧
  (∀ a ∈ roots, ∀ b ∈ roots, a ≠ b → Disjoint a.leaves b.leaves) ∧
  roots.biUnion Node.leaves = Finset.univ

def canonical {n : ℕ} (anchor : Taxon n) (side : Side n) : Side n :=
  if anchor ∈ side then Finset.univ \ side else side

def signature {n : ℕ} (anchor : Taxon n) (roots : Forest n) : Family n :=
  (roots.biUnion Node.formed).image (fun a => canonical anchor a.leaves)

def profile {n : ℕ} (roots : Forest n) : Finset (Side n × Family n) :=
  roots.image (fun a => (a.leaves, a.formed.image Node.leaves))

def cross {n : ℕ} (d : Matrix n) (a b : Node n) : ℚ :=
  ∑ x : Taxon n, ∑ y : Taxon n, a.weight x * d x y * b.weight y

def offset {n : ℕ} (d : Matrix n) : Node n → ℚ
  | .tip _ => 0
  | .join a b => cross d a b / 2

def settledNode {n : ℕ} (d : Matrix n) : Node n → ℚ
  | .tip _ => 0
  | .join a b => settledNode d a + settledNode d b
      + (cross d a b - offset d a - offset d b)

structure State (n : ℕ) where
  roots : Forest n
  dist : Node n → Node n → ℚ
  settled : ℚ

def initial {n : ℕ} (d : Matrix n) : State n where
  roots := (Finset.univ : Side n).image Node.tip
  dist := fun a b =>
    match a, b with
    | .tip x, .tip y => d x y
    | _, _ => 0
  settled := 0

def reduced {n : ℕ} (s : State n) (a b : Node n) : State n where
  roots := insert (.join a b) ((s.roots.erase a).erase b)
  settled := s.settled + s.dist a b
  dist := fun x y =>
    if x = y then 0
    else if x = .join a b then (s.dist a y + s.dist b y - s.dist a b) / 2
    else if y = .join a b then (s.dist a x + s.dist b x - s.dist a b) / 2
    else s.dist x y

def pairAvailable {n : ℕ} (s : State n) (a b : Node n) : Prop :=
  4 ≤ s.roots.card ∧ a ∈ s.roots ∧ b ∈ s.roots ∧ a ≠ b

def total {n : ℕ} (s : State n) : ℚ :=
  (∑ a ∈ s.roots, ∑ b ∈ s.roots.erase a, s.dist a b) / 2

def score {n : ℕ} (s : State n) : ℚ :=
  s.settled + total s / (s.roots.card - 1 : ℚ)

def qScore {n : ℕ} (s : State n) (a b : Node n) : ℚ :=
  (s.roots.card - 2 : ℚ) * s.dist a b
    - (∑ c ∈ s.roots.erase a, s.dist a c)
    - (∑ c ∈ s.roots.erase b, s.dist b c)

inductive Refines {n : ℕ} : State n → State n → Prop
  | refl (s : State n) : Refines s s
  | next {s t : State n} {a b : Node n} :
      Refines s t → pairAvailable t a b → Refines s (reduced t a b)

def Coherent {n : ℕ} (d : Matrix n) : Prop :=
  (∀ x, d x x = 0) ∧ ∀ x y, d x y = d y x

def admissible {n : ℕ} (s : State n) (ε ρ : ℚ) (a b : Node n) : Prop :=
  pairAvailable s a b ∧
  ∃ u v, pairAvailable s u v ∧
    (∀ x y, pairAvailable s x y → score (reduced s u v) ≤ score (reduced s x y)) ∧
    score (reduced s a b) ≤ score (reduced s u v) + ε + ρ * |score (reduced s u v)|

inductive ZeroReach {n : ℕ} : State n → State n → Prop
  | refl (s : State n) : ZeroReach s s
  | next {s t : State n} {a b : Node n} :
      ZeroReach s t → admissible t 0 0 a b → ZeroReach s (reduced t a b)

def cherryMatrix (h : ℕ) : Matrix (2 * h) :=
  fun x y => if x = y then 0 else if x.val / 2 = y.val / 2 then 2 else 4

def completionLower {n : ℕ} (s : State n) (minimum : Node n → ℚ) : Prop :=
  ∀ a ∈ s.roots,
    (∀ b ∈ s.roots.erase a, minimum a ≤ s.dist a b) ∧
      ∃ b ∈ s.roots.erase a, minimum a = s.dist a b

def compatible {n : ℕ} (a b : Side n) : Prop :=
  Disjoint a b ∨ a ⊆ b ∨ b ⊆ a ∨ a ∪ b = Finset.univ

def validSplitSet {n : ℕ} (anchor : Taxon n) (p : Family n) : Prop :=
  (∀ a ∈ p, anchor ∉ a ∧ 2 ≤ a.card ∧ 2 ≤ n - a.card) ∧
  (∀ a ∈ p, ∀ b ∈ p, compatible a b)

def rf {n : ℕ} (a b : Family n) : ℕ := (a \ b).card + (b \ a).card

noncomputable def badSplits {n : ℕ} (p r : Family n) : Family n := by
  classical
  exact r.filter fun b => ∃ a ∈ p, ¬ compatible a b

noncomputable def bad {n : ℕ} (p r : Family n) : ℕ := (badSplits p r).card

def separation {n : ℕ} (d : Family n → Family n → ℚ)
    (s : Finset (Family n)) (radius : ℚ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → radius ≤ d a b

def minDistance {n : ℕ} (d : Family n → Family n → ℚ)
    (s : Finset (Family n)) (point : Family n) (r : ℚ) : Prop :=
  (∀ a ∈ s, r ≤ d point a) ∧ ∃ a ∈ s, r = d point a

def farthestFirst {n : ℕ} (d : Family n → Family n → ℚ)
    (pool : Finset (Family n)) (k : ℕ) (selected : ℕ → Finset (Family n)) : Prop :=
  selected 0 = ∅ ∧
    ∀ i < k, ∃ p ∈ pool \ selected i, selected (i+1) = insert p (selected i) ∧
      (i ≠ 0 → ∃ r, minDistance d (selected i) p r ∧
        ∀ q ∈ pool \ selected i, ∀ u, minDistance d (selected i) q u → u ≤ r)

end SimilarityMNJ
