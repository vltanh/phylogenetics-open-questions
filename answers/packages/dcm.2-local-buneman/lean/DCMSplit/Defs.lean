module

public import Mathlib

noncomputable section

@[expose] public section

namespace DCMSplit

open scoped BigOperators

/-- A finite tree with a unique simple path and a specified set of labelled tips. -/
structure Reference (V X : Type*) [Fintype V] [Fintype X] [DecidableEq V] where
  adj : V → V → Bool
  symmetric : ∀ a b, adj a b = adj b a
  loopless : ∀ a, adj a a = false
  path : V → V → List V
  unique_path : ∀ a b, ∃! xs : List V,
    xs.head? = some a ∧ xs.getLast? = some b ∧ xs.Nodup ∧
      (∀ (i : ℕ) (h : i + 1 < xs.length),
        adj xs[i] xs[i + 1] = true)
  path_valid : ∀ a b, (path a b).head? = some a ∧
    (path a b).getLast? = some b ∧ (path a b).Nodup ∧
      (∀ (i : ℕ) (h : i + 1 < (path a b).length),
        adj (path a b)[i] (path a b)[i + 1] = true)
  tip : X → V
  tip_inj : Function.Injective tip
  tips : ∀ v, (∃ x, tip x = v) ↔
    (Finset.univ.filter fun u => adj v u = true).card = 1
  no_degree_two : ∀ v, (Finset.univ.filter fun u => adj v u = true).card ≠ 2
  length : V → V → ℝ
  length_symm : ∀ a b, length a b = length b a
  length_pos : ∀ a b, adj a b = true → 0 < length a b

noncomputable def pathLength {V : Type*} (weight : V → V → ℝ) : List V → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => weight a b + pathLength weight (b :: rest)

noncomputable def distance {V X : Type*} [Fintype V] [Fintype X] [DecidableEq V]
    (S : Reference V X) (a b : X) : ℝ :=
  pathLength S.length (S.path (S.tip a) (S.tip b))

def inward {V X : Type*} [Fintype V] [Fintype X] [DecidableEq V]
    (S : Reference V X) (u : V) : Prop := ¬ ∃ a, S.tip a = u

def inDirection {V X : Type*} [Fintype V] [Fintype X] [DecidableEq V]
    (S : Reference V X) (u v : V) (a : X) : Prop :=
  v ∈ S.path u (S.tip a)

noncomputable def side {V X : Type*} [Fintype V] [Fintype X] [DecidableEq V]
    (S : Reference V X) (u v : V) : Finset X := by
  classical
  exact Finset.univ.filter (inDirection S u v)

def representative {V X : Type*} [Fintype V] [Fintype X] [DecidableEq V]
    [LinearOrder X] (S : Reference V X) (u v : V) (a : X) : Prop :=
  inDirection S u v a ∧ ∀ b, inDirection S u v b →
    let da := pathLength S.length (S.path u (S.tip a))
    let db := pathLength S.length (S.path u (S.tip b))
    da < db ∨ (da = db ∧ a ≤ b)

def offEdgeRep {V X : Type*} [Fintype V] [Fintype X] [DecidableEq V]
    [LinearOrder X] (S : Reference V X) (u v : V) (a : X) : Prop :=
  ∃ w, S.adj u w = true ∧ w ≠ v ∧ representative S u w a

abbrev PairScheme (V X : Type*) := V → V → X → X → Prop

def spanningPairs {V X : Type*} [Fintype V] [Fintype X] [DecidableEq V] [LinearOrder X]
    (S : Reference V X) (F : PairScheme V X) : Prop :=
  ∀ u v, S.adj u v = true → inward S u → inward S v →
    (∀ a b, F u v a b → a ≠ b ∧ offEdgeRep S u v a ∧ offEdgeRep S u v b ∧ F u v b a) ∧
    (∀ a b, offEdgeRep S u v a → offEdgeRep S u v b → Relation.ReflTransGen (F u v) a b)

structure Quartet (X : Type*) where
  a : X
  b : X
  c : X
  d : X

def Quartet.labels {X : Type*} [DecidableEq X] (q : Quartet X) : Finset X :=
  {q.a, q.b, q.c, q.d}

def witnessAt {V X : Type*} [Fintype V] [Fintype X] [DecidableEq V]
    (S : Reference V X) (F : PairScheme V X) (u v : V) (q : Quartet X) : Prop :=
  S.adj u v = true ∧ inward S u ∧ inward S v ∧ F u v q.a q.b ∧ F v u q.c q.d

def witnessGraph {V X : Type*} [Fintype V] [Fintype X] [DecidableEq V] [DecidableEq X]
    (S : Reference V X) (F : PairScheme V X) (a b : X) : Prop :=
  a ≠ b ∧ ∃ u v q, witnessAt S F u v q ∧ a ∈ q.labels ∧ b ∈ q.labels

/-- Both orientations of every split, including terminal splits. -/
abbrev Splits (X : Type*) := Set (Finset X)

def referenceSplits {V X : Type*} [Fintype V] [Fintype X] [DecidableEq V]
    (S : Reference V X) : Splits X :=
  {A | ∃ u v, S.adj u v = true ∧ side S u v = A}

def restrictSplits {X : Type*} [DecidableEq X] (R : Splits X) (Z : Finset X) :
    Splits X :=
  {B | B.Nonempty ∧ B ⊂ Z ∧ ∃ A ∈ R, B = A ∩ Z}

def displays {X : Type*} [DecidableEq X] (R : Splits X) (q : Quartet X) : Prop :=
  ∃ A ∈ R, q.a ∈ A ∧ q.b ∈ A ∧ q.c ∉ A ∧ q.d ∉ A

/-- The exact one-leaf conservative SCM in split coordinates.
For a common backbone edge, cuts with the same overlap restriction form
a chain. The collision rule keeps only its outermost cuts, extending them
on the side determined by that endpoint. -/
noncomputable def insertSCM {X : Type*} [DecidableEq X]
    (Y Z : Finset X) (anchor leaf : X) (suffix «local» : Splits X) : Splits X :=
  let fibre := fun (A B : Finset X) => A ∈ suffix ∧ A ∩ Z = B
  let out := fun (C : Finset X) =>
    C = Y ∨ ∃ A ∈ suffix, anchor ∈ A ∧
      let B := A ∩ Z
      if B = Z then C = insert leaf A else
        (insert leaf B ∈ «local» ∧ C = insert leaf A ∧
          (B ∉ «local» ∨ ∀ D, fibre D B → D ⊆ A)) ∨
        (B ∈ «local» ∧ C = A ∧
          (insert leaf B ∉ «local» ∨ ∀ D, fibre D B → A ⊆ D))
  {C | out C ∨ out (insert leaf Y \ C)}

def earlier {X : Type*} (order : List X) (a b : X) : Prop :=
  ∃ l m r : List X, order = l ++ [a] ++ m ++ [b] ++ r

def perfectOrder {X : Type*} (G : X → X → Prop) (order : List X) : Prop :=
  order.Nodup ∧ ∀ x y z, earlier order x y → earlier order x z →
    G x y → G x z → y ≠ z → G y z

noncomputable def laterNeighbors {X : Type*} [DecidableEq X]
    (G : X → X → Prop) (order : List X) (x : X) : Finset X := by
  classical
  exact order.toFinset.filter fun y => earlier order x y ∧ G x y

/-- Each local tree is indexed by the leaf inserted by that clique.
The last four leaves form the starting clique when there are at least
four leaves in a 3-connected chordal graph. -/
inductive SCARun {X : Type*} [DecidableEq X] (G : X → X → Prop)
    (order : List X) (charts : X → Splits X) :
    List X → Splits X → Prop where
  | start (a b c d : X) : SCARun G order charts [a, b, c, d] (charts a)
  | step (x anchor : X) (rest : List X) (suffix : Splits X)
      (hanchor : anchor ∈ laterNeighbors G order x)
      (hnext : SCARun G order charts rest suffix) :
      SCARun G order charts (x :: rest)
        (insertSCM rest.toFinset (laterNeighbors G order x) anchor x suffix (charts x))

def margin {X : Type*} (D : X → X → ℝ) (q : Quartet X) : ℝ :=
  min (D q.a q.c + D q.b q.d) (D q.a q.d + D q.b q.c) -
    (D q.a q.b + D q.c q.d)

def buneman {X : Type*} [DecidableEq X] (D : X → X → ℝ) (C : Finset X) :
    Splits X :=
  {A | A.Nonempty ∧ A ⊂ C ∧ ∀ q : Quartet X, q.labels.card = 4 → q.labels ⊆ C →
    q.a ∈ A → q.b ∈ A → q.c ∉ A → q.d ∉ A → 0 < margin D q}

def nearError {X : Type*} (d estimated : X → X → ℝ) (Q epsilon : ℝ) : Prop :=
  ∀ i j, min (d i j) (estimated i j) ≤ Q → |estimated i j - d i j| ≤ epsilon

noncomputable def jcMismatchMargin (Q epsilon : ℝ) : ℝ :=
  (3 / 4) * Real.exp (-4 * Q / 3) * (1 - Real.exp (-4 * epsilon / 3))

def validSystem {X : Type*} [DecidableEq X] (C : Finset X) (R : Splits X) : Prop :=
  (∀ A ∈ R, A.Nonempty ∧ A ⊂ C ∧ C \ A ∈ R) ∧
  (2 ≤ C.card → ∀ x ∈ C, {x} ∈ R) ∧
  ∀ A ∈ R, ∀ B ∈ R, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A ∨ A ∪ B = C

noncomputable def clique {X : Type*} [DecidableEq X] (G : X → X → Prop)
    (order : List X) (x : X) : Finset X :=
  insert x (laterNeighbors G order x)

def threshold {X : Type*} [DecidableEq X] (D : X → X → ℝ) (q : ℝ)
    (x y : X) : Prop := x ≠ y ∧ D x y ≤ q

def graphIncluded {X : Type*} (H G : X → X → Prop) : Prop :=
  ∀ x y, H x y → G x y

def chordal {X : Type*} [Fintype X] (G : X → X → Prop) : Prop :=
  ∃ order : List X, (∀ x, x ∈ order) ∧ perfectOrder G order

def minimumFill {X : Type*} [Fintype X] [DecidableEq X]
    (D : X → X → ℝ) (q : ℝ) (G : X → X → Prop) : Prop :=
  chordal G ∧ graphIncluded (threshold D q) G ∧
  ∀ H : X → X → Prop, chordal H → graphIncluded (threshold D q) H →
    ∀ b : ℝ, q ≤ b → (∀ x y, H x y → D x y ≤ b) → ∀ x y, G x y → D x y ≤ b

def retainsLong {V W X : Type*} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] (S : Reference V X) (T : Reference W X)
    (epsilon : ℝ) : Prop :=
  referenceSplits S ⊆ referenceSplits T ∧
  ∀ u v, S.adj u v = true → inward S u → inward S v →
    ∃ a b, T.adj a b = true ∧ side T a b = side S u v ∧
      2 * epsilon < T.length a b

def isClique {X : Type*} (G : X → X → Prop) (C : Finset X) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G x y

def maximalClique {X : Type*} (G : X → X → Prop) (C : Finset X) : Prop :=
  isClique G C ∧ ∀ D, C ⊂ D → ¬ isClique G D

noncomputable def bunemanCharts {X : Type*} [DecidableEq X] (G : X → X → Prop)
    (order : List X) (D : X → X → ℝ) (cover : X → Finset X) : X → Splits X :=
  fun x => restrictSplits (buneman D (cover x)) (clique G order x)

def spanVertex {V X : Type*} [Fintype V] [Fintype X] [DecidableEq V]
    (S : Reference V X) (Z : Finset X) (u : V) : Prop :=
  ∃ a ∈ Z, ∃ b ∈ Z, u ∈ S.path (S.tip a) (S.tip b)

noncomputable def spanDegree {V X : Type*} [Fintype V] [Fintype X] [DecidableEq V]
    (S : Reference V X) (Z : Finset X) (u : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun w => S.adj u w = true ∧ spanVertex S Z w).card

def spanEdgePath {V X : Type*} [Fintype V] [Fintype X] [DecidableEq V]
    (S : Reference V X) (Z : Finset X) (u v : V) : Prop :=
  u ≠ v ∧ spanVertex S Z u ∧ spanVertex S Z v ∧
  spanDegree S Z u ≠ 2 ∧ spanDegree S Z v ≠ 2 ∧
  ∀ w ∈ S.path u v, w ≠ u → w ≠ v → spanDegree S Z w = 2

def onGatePath {V X : Type*} [Fintype V] [Fintype X] [DecidableEq V] [DecidableEq X]
    (S : Reference V X) (Z : Finset X) (u v : V) (a : X) : Prop :=
  a ∉ Z ∧ ∃ w ∈ S.path u v, spanVertex S Z w ∧
    ∀ g, spanVertex S Z g → w ∈ S.path (S.tip a) g

abbrev FiveTaxon := Fin 5

/-- Distances in the fixed positive tree with cherries ac and de. -/
def fiveTrue (x y : FiveTaxon) : ℝ :=
  if x = y then 0 else
    match min x.val y.val, max x.val y.val with
    | 0, 2 => 19
    | 0, _ => 49 / 4
    | 1, 2 => 45 / 4
    | 1, _ => 4
    | 2, _ => 45 / 4
    | _, _ => 2

def fiveObserved (eps : ℝ) (x y : FiveTaxon) : ℝ :=
  if x = y then 0 else
    match min x.val y.val, max x.val y.val with
    | 0, 2 => 22
    | 0, _ => 49 / 4 + eps
    | 1, 2 => 45 / 4 + eps / 2
    | 1, _ => 4
    | 2, _ => 45 / 4
    | _, _ => 2

def scannedCutoff {X : Type*} (D : X → X → ℝ) (q : ℝ) : Prop :=
  ∃ x y, x ≠ y ∧ D x y = q

/-- Whole-taxon candidates. A complete triangulated graph has just one maximal
clique and can use its Buneman tree directly. -/
def thresholdCandidate {X : Type*} [Fintype X] [DecidableEq X]
    (D : X → X → ℝ) (q : ℝ) (out : Splits X) : Prop :=
  scannedCutoff D q ∧ ∃ G : X → X → Prop,
    minimumFill D q G ∧ (∀ x y, Relation.ReflTransGen G x y) ∧
    ((∀ x y, x ≠ y → G x y) ∧ out = buneman D Finset.univ ∨
      ¬ (∀ x y, x ≠ y → G x y) ∧
      ∃ order : List X, ∃ cover : X → Finset X,
        perfectOrder G order ∧ (∀ x, x ∈ order) ∧
        (∀ x, clique G order x ⊆ cover x ∧ maximalClique G (cover x)) ∧
        SCARun G order (bunemanCharts G order D cover) order out)

/-- At five taxa each nontrivial split has a unique two-leaf side. -/
def cherries (out : Splits FiveTaxon) : Set (Finset FiveTaxon) :=
  {A | A ∈ out ∧ A.card = 2}

def fiveSelected (D : FiveTaxon → FiveTaxon → ℝ) (q : ℝ) (out : Splits FiveTaxon) :
    Prop :=
  thresholdCandidate D q out ∧ ∀ r other, thresholdCandidate D r other →
    (cherries other).ncard < (cherries out).ncard ∨
    (cherries other).ncard = (cherries out).ncard ∧ r ≤ q

abbrev StatePattern := FiveTaxon → Fin 4

def taxonPairs : Finset (FiveTaxon × FiveTaxon) :=
  Finset.univ.filter fun ij => ij.1 < ij.2

def pairSignal (x : StatePattern) (ij : FiveTaxon × FiveTaxon) : ℚ :=
  if x ij.1 = x ij.2 then 3 else -1

def pairMass (r : FiveTaxon × FiveTaxon → ℚ) (x : StatePattern) : ℚ :=
  (1 + ∑ ij ∈ taxonPairs, r ij * pairSignal x ij) / 4^5

end DCMSplit
