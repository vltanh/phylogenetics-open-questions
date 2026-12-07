module
public import Mathlib

@[expose] public section
open scoped Classical BigOperators
-- BEGIN SHARED DEFINITIONS
namespace QuartetDominance

/-- An edge-rooted presentation. Internal branching is binary. -/
inductive Shape (n : ℕ) where
  | leaf (x : Fin n)
  | fork (left right : Shape n)

def Shape.labels {n : ℕ} : Shape n → List (Fin n)
  | .leaf x => [x]
  | .fork l r => l.labels ++ r.labels

/-- Every child edge cuts off a rooted subtree, including either root child. -/
def Shape.clusters {n : ℕ} : Shape n → List (List (Fin n))
  | .leaf x => [[x]]
  | .fork l r => (l.labels ++ r.labels) :: (l.clusters ++ r.clusters)

def Shape.complete {n : ℕ} (t : Shape n) : Prop :=
  t.labels.Nodup ∧ ∀ x : Fin n, x ∈ t.labels

def separates {n : ℕ} (t : Shape n) (a b c d : Fin n) : Prop :=
  ∃ s ∈ t.clusters,
    (a ∈ s ∧ b ∈ s ∧ c ∉ s ∧ d ∉ s) ∨
    (c ∈ s ∧ d ∈ s ∧ a ∉ s ∧ b ∉ s)

/-- The increasing enumeration of four distinct taxa, counted once. -/
abbrev Quad (n : ℕ) := {xs : Fin 4 → Fin n // StrictMono xs}

noncomputable instance quadFintype (n : ℕ) : Fintype (Quad n) := Fintype.ofFinite _

def displays {n : ℕ} (t : Shape n) (Q : Quad n) (j : Fin 3) : Prop :=
  let x := Q.val
  if j = 0 then separates t (x 0) (x 1) (x 2) (x 3)
  else if j = 1 then separates t (x 0) (x 2) (x 1) (x 3)
  else separates t (x 0) (x 3) (x 1) (x 2)

/-- Quartet codes are identified only when all their displayed resolutions agree.
A witness is a complete tree having exactly this code. -/
abbrev Topology (n : ℕ) :=
  { r : Quad n → Fin 3 // ∃ t : Shape n, t.complete ∧
    ∀ Q j, displays t Q j ↔ r Q = j }

abbrev Profile (n : ℕ) := Multiset (Topology n)

noncomputable def frequency {n : ℕ} (P : Profile n) (Q : Quad n) (j : Fin 3) : ℕ :=
  (P.filter (fun t => t.val Q = j)).card

noncomputable def score {n : ℕ} (P : Profile n) (t : Topology n) : ℕ :=
  ∑ Q : Quad n, frequency P Q (t.val Q)

def achievesMiddle {n : ℕ} (P : Profile n) (t : Topology n) : Prop :=
  ∀ Q : Quad n, ∃ lo hi : Fin 3,
    frequency P Q lo < frequency P Q (t.val Q) ∧
    frequency P Q (t.val Q) < frequency P Q hi

def witness {n : ℕ} (P : Profile n) : Prop :=
  ∃ t : Topology n, (∀ Q, t.val Q = 0) ∧ achievesMiddle P t ∧
    ∀ s : Topology n, s ≠ t → score P s < score P t

abbrev Weights (n : ℕ) := Quad n → Fin 3 → ℤ

def realizes {n : ℕ} (P : Profile n) (w : Weights n) (b : ℤ) : Prop :=
  ∀ Q j, (frequency P Q j : ℤ) = b + 3 * w Q j - ∑ k : Fin 3, w Q k

noncomputable def normOne {n : ℕ} (w : Weights n) : ℕ :=
  ∑ Q : Quad n, ∑ j : Fin 3, (w Q j).natAbs

end QuartetDominance
namespace QuartetDominance

noncomputable def weightedScore {n : ℕ} (w : Weights n) (t : Topology n) : ℤ :=
  ∑ Q : Quad n, w Q (t.val Q)

def rankedMiddle {n : ℕ} (w : Weights n) (t : Topology n) : Prop :=
  ∀ Q : Quad n, ∃ lo hi : Fin 3,
    w Q lo < w Q (t.val Q) ∧ w Q (t.val Q) < w Q hi

def grouped {n : ℕ} (t : Shape n) (a b : Fin n) (outside : List (Fin n)) : Bool :=
  t.clusters.any (fun s => s.contains a && s.contains b && outside.all (!s.contains ·))

def signature (t : Shape 4) (a b c : Fin 4) : Fin 3 :=
  if grouped t a b [c] then 0 else if grouped t a c [b] then 1 else 2

def quartetCode {n : ℕ} (t : Shape n) (a b c d : Fin n) : Fin 3 :=
  if grouped t a b [c, d] || grouped t c d [a, b] then 0
  else if grouped t a c [b, d] || grouped t b d [a, c] then 1
  else 2

def cherry {n : ℕ} (a b : Fin n) : Shape n := .fork (.leaf a) (.leaf b)

def plusShapes : List (Shape 4) := [
  .fork (.leaf 0) (.fork (.leaf 1) (cherry 2 3)),
  .fork (.fork (cherry 0 1) (.leaf 2)) (.leaf 3),
  .fork (.fork (cherry 0 1) (.leaf 3)) (.leaf 2)]

def minusShapes : List (Shape 4) := [
  .fork (cherry 0 1) (cherry 2 3),
  .fork (.fork (.leaf 0) (cherry 1 2)) (.leaf 3),
  .fork (.fork (.leaf 0) (cherry 1 3)) (.leaf 2)]

def fiveShapes : List (Shape 5) :=
  (List.finRange 5).flatMap fun center =>
    match (List.finRange 5).erase center with
    | [a, b, c, d] => [
        .fork (.leaf center) (.fork (cherry a b) (cherry c d)),
        .fork (.leaf center) (.fork (cherry a c) (cherry b d)),
        .fork (.leaf center) (.fork (cherry a d) (cherry b c))]
    | _ => []

def blockWord (t : Shape 5) : List (Fin 3) :=
  [quartetCode t 0 1 2 3, quartetCode t 0 1 2 4, quartetCode t 0 1 3 4,
    quartetCode t 0 2 3 4, quartetCode t 1 2 3 4]

def blockScore (t : Shape 5) : ℤ :=
  ((blockWord t).zipWith (fun value bad => if value = 0 then 0 else
    if value = bad then -5 else 1) [1, 2, 1, 1, 2]).sum

end QuartetDominance
-- END SHARED DEFINITIONS
