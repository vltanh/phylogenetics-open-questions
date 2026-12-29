module

public import Mathlib

@[expose] public section

namespace ExpectedSubtrees

open scoped BigOperators

def lcp : List Bool → List Bool → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => if a = b then lcp as bs + 1 else 0

/-- Literal binary leaf addresses. The strict inequality says that no leaf address is
    a prefix of another. The prefix tree, with unary vertices suppressed, is the tree. -/
structure LeafTree (n : ℕ) where
  address : Option (Fin n) → List Bool
  separated : ∀ a b, a ≠ b → lcp (address a) (address b) < (address a).length

structure Query (n : ℕ) where
  out : Option (Fin n)
  left : Option (Fin n)
  right : Option (Fin n)
  deriving DecidableEq

/-- The rooted triple `out | left right`, defined by actual lowest-common-ancestor depths. -/
def Displays {n : ℕ} (T : LeafTree n) (q : Query n) : Prop :=
  lcp (T.address q.out) (T.address q.left) <
      lcp (T.address q.left) (T.address q.right) ∧
  lcp (T.address q.out) (T.address q.right) <
      lcp (T.address q.left) (T.address q.right)

def anchorQuery {n : ℕ} (a b : Fin n) : Query n :=
  ⟨some a, some b, none⟩

structure BetweenConstraint (n : ℕ) where
  first : Fin n
  middle : Fin n
  last : Fin n
  first_middle : first ≠ middle
  first_last : first ≠ last
  middle_last : middle ≠ last
  deriving DecidableEq

def firstQuery {n : ℕ} (t : BetweenConstraint n) : Query n :=
  ⟨some t.first, some t.middle, some t.last⟩

def lastQuery {n : ℕ} (t : BetweenConstraint n) : Query n :=
  ⟨some t.last, some t.first, some t.middle⟩

def CoOccurs {n : ℕ} (I : Finset (BetweenConstraint n)) (a b : Fin n) : Prop :=
  a ≠ b ∧ ∃ t ∈ I,
    (a = t.first ∨ a = t.middle ∨ a = t.last) ∧
    (b = t.first ∨ b = t.middle ∨ b = t.last)

/-- At most six anchor queries and two endpoint queries per input constraint.
    Duplicate queries have the same prescribed marginal and can be removed. -/
def IsQuery {n : ℕ} (I : Finset (BetweenConstraint n)) (q : Query n) : Prop :=
  (∃ a b, CoOccurs I a b ∧ q = anchorQuery a b) ∨
  (∃ t ∈ I, q = firstQuery t ∨ q = lastQuery t)

def localQueries {n : ℕ} (t : BetweenConstraint n) : List (Query n) :=
  [anchorQuery t.first t.middle, anchorQuery t.middle t.first,
   anchorQuery t.first t.last, anchorQuery t.last t.first,
   anchorQuery t.middle t.last, anchorQuery t.last t.middle,
   firstQuery t, lastQuery t]

noncomputable def queryList {n : ℕ} (I : Finset (BetweenConstraint n)) : List (Query n) :=
  I.toList.flatMap localQueries

structure Ranking (n : ℕ) where
  ceiling : ℕ
  position : Fin n → ℕ
  below : ∀ a, position a < ceiling
  injective : Function.Injective position

def Between {n : ℕ} (r : Ranking n) (t : BetweenConstraint n) : Prop :=
  (r.position t.first < r.position t.middle ∧
    r.position t.middle < r.position t.last) ∨
  (r.position t.last < r.position t.middle ∧
    r.position t.middle < r.position t.first)

def Satisfiable {n : ℕ} (I : Finset (BetweenConstraint n)) : Prop :=
  ∃ r : Ranking n, ∀ t ∈ I, Between r t

noncomputable def bit (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

structure Mixture (n k : ℕ) where
  tree : Fin k → LeafTree n
  weight : Fin k → ℝ
  nonnegative : ∀ i, 0 ≤ weight i
  normalized : ∑ i, weight i = 1

noncomputable def mass {n k : ℕ} (μ : Mixture n k) (q : Query n) : ℝ :=
  ∑ i, μ.weight i * bit (Displays (μ.tree i) q)

def Coherent {n : ℕ} (I : Finset (BetweenConstraint n)) : Prop :=
  ∃ k, ∃ μ : Mixture n k, ∀ q, IsQuery I q → mass μ q = 1 / 2

def TwoCoherent {n : ℕ} (I : Finset (BetweenConstraint n)) : Prop :=
  ∃ T U : LeafTree n, ∀ q, IsQuery I q →
    bit (Displays T q) + bit (Displays U q) = 1

def rank {n : ℕ} (T : LeafTree n) (a : Fin n) : ℕ :=
  lcp (T.address (some a)) (T.address none)

def spineWord (k : ℕ) : List Bool := List.replicate k true ++ [false]

def caterpillarAddress {n : ℕ} (r : Ranking n) : Option (Fin n) → List Bool
  | none => List.replicate r.ceiling true
  | some a => spineWord (r.position a)

end ExpectedSubtrees

namespace ExpectedSubtreesChallenge

open ExpectedSubtrees
open scoped BigOperators

theorem lcp_of_lt (x y z : List Bool) (h : lcp x z < lcp y z) :
    lcp x y = lcp x z := by
  sorry

theorem anchor_iff {n : ℕ} (T : LeafTree n) (a b : Fin n) :
    Displays T (anchorQuery a b) ↔ rank T a < rank T b := by
  sorry

theorem rank_triplet_iff {n : ℕ} (T : LeafTree n) (a b c : Fin n)
    (hab : rank T a ≠ rank T b) (hac : rank T a ≠ rank T c)
    (hbc : rank T b ≠ rank T c) :
    Displays T ⟨some a, some b, some c⟩ ↔
      rank T a < rank T b ∧ rank T a < rank T c := by
  sorry

theorem pair_forcing {n k : ℕ} (μ : Mixture n k) (P Q : Fin k → Prop)
    (disjoint : ∀ i, ¬ (P i ∧ Q i))
    (hp : ∑ i, μ.weight i * bit (P i) = 1 / 2)
    (hq : ∑ i, μ.weight i * bit (Q i) = 1 / 2)
    (i : Fin k) (hi : 0 < μ.weight i) : P i ∨ Q i := by
  sorry

theorem support_mean {n k : ℕ} (μ : Mixture n k) (g : Fin k → ℝ) (c : ℝ)
    (lower : ∀ i, 0 < μ.weight i → c ≤ g i)
    (mean : ∑ i, μ.weight i * g i = c)
    (i : Fin k) (hi : 0 < μ.weight i) : g i = c := by
  sorry

theorem middle_on_support {n k : ℕ} {I : Finset (BetweenConstraint n)}
    (μ : Mixture n k) (hm : ∀ q, IsQuery I q → mass μ q = 1 / 2)
    (t : BetweenConstraint n) (ht : t ∈ I) (i : Fin k) (hi : 0 < μ.weight i) :
    (rank (μ.tree i) t.first < rank (μ.tree i) t.middle ∧
      rank (μ.tree i) t.middle < rank (μ.tree i) t.last) ∨
    (rank (μ.tree i) t.last < rank (μ.tree i) t.middle ∧
      rank (μ.tree i) t.middle < rank (μ.tree i) t.first) := by
  sorry

theorem queryList_length {n : ℕ} (I : Finset (BetweenConstraint n)) :
    (queryList I).length = 8 * I.card := by
  sorry

theorem queryList_spec {n : ℕ} (I : Finset (BetweenConstraint n)) (q : Query n) :
    q ∈ queryList I ↔ IsQuery I q := by
  sorry

theorem generated_proper {n : ℕ} (I : Finset (BetweenConstraint n))
    (q : Query n) (hq : IsQuery I q) :
    q.out ≠ q.left ∧ q.out ≠ q.right ∧ q.left ≠ q.right := by
  sorry

theorem coherent_iff_between {n : ℕ} (I : Finset (BetweenConstraint n)) :
    Coherent I ↔ Satisfiable I := by
  sorry

theorem coherent_iff_two {n : ℕ} (I : Finset (BetweenConstraint n)) :
    Coherent I ↔ TwoCoherent I := by
  sorry

theorem short_penalty {n : ℕ} (T : LeafTree n) (t : BetweenConstraint n) :
    bit (¬ ((rank T t.first < rank T t.middle ∧ rank T t.middle < rank T t.last) ∨
      (rank T t.last < rank T t.middle ∧ rank T t.middle < rank T t.first))) ≤
      6 - (2 * bit (Displays T (anchorQuery t.first t.middle)) +
      3 * bit (Displays T (anchorQuery t.middle t.first)) +
      2 * bit (Displays T (anchorQuery t.middle t.last)) +
      2 * bit (Displays T (firstQuery t)) + 3 * bit (Displays T (lastQuery t))) := by
  sorry

theorem short_error {n k : ℕ} (μ : Mixture n k) (t : BetweenConstraint n)
    {ε : ℝ} (ha : 1 / 2 - ε ≤ mass μ (anchorQuery t.first t.middle))
    (hb : 1 / 2 - ε ≤ mass μ (anchorQuery t.middle t.first))
    (hc : 1 / 2 - ε ≤ mass μ (anchorQuery t.middle t.last))
    (he : 1 / 2 - ε ≤ mass μ (firstQuery t)) (hf : 1 / 2 - ε ≤ mass μ (lastQuery t)) :
    ∑ i, μ.weight i * bit (¬ ((rank (μ.tree i) t.first < rank (μ.tree i) t.middle ∧
        rank (μ.tree i) t.middle < rank (μ.tree i) t.last) ∨
      (rank (μ.tree i) t.last < rank (μ.tree i) t.middle ∧
        rank (μ.tree i) t.middle < rank (μ.tree i) t.first))) ≤ 12 * ε := by
  sorry

theorem short_decode {n k : ℕ} (μ : Mixture n k) (I : Finset (BetweenConstraint n))
    {ε : ℝ} (he : 12 * ε * I.card < 1)
    (hm : ∀ t ∈ I, 1 / 2 - ε ≤ mass μ (anchorQuery t.first t.middle) ∧
       1 / 2 - ε ≤ mass μ (anchorQuery t.middle t.first) ∧
       1 / 2 - ε ≤ mass μ (anchorQuery t.middle t.last) ∧
       1 / 2 - ε ≤ mass μ (firstQuery t) ∧ 1 / 2 - ε ≤ mass μ (lastQuery t)) :
    Satisfiable I := by
  sorry

theorem opposite_rankings {n : ℕ} (T : LeafTree n) :
    ∃ r s : Ranking n, (∀ a b, rank T a < rank T b →
      r.position a < r.position b ∧ s.position a < s.position b) ∧
    ∀ a b, a ≠ b → rank T a = rank T b →
      (r.position a < r.position b ↔ s.position b < s.position a) := by
  sorry

theorem paired_penalty {n : ℕ} (T : LeafTree n) (t : BetweenConstraint n)
    (r s : Ranking n) (hlt : ∀ a b, rank T a < rank T b →
      r.position a < r.position b ∧ s.position a < s.position b)
    (heq : ∀ a b, a ≠ b → rank T a = rank T b →
      (r.position a < r.position b ↔ s.position b < s.position a)) :
    let A := bit (Displays T (anchorQuery t.first t.middle))
    let B := bit (Displays T (anchorQuery t.middle t.first))
    let C := bit (Displays T (anchorQuery t.middle t.last))
    let D := bit (Displays T (anchorQuery t.last t.middle))
    let E := bit (Displays T (firstQuery t))
    let F := bit (Displays T (lastQuery t))
    let misses := bit (¬ Between r t) + bit (¬ Between s t)
    misses ≤ 9 - (2*A + 4*B + 3*C + 4*E + 5*F) ∧
    misses ≤ 8 - (A + 3*B + 3*C + D + 4*E + 4*F) := by
  sorry

theorem weighted_rounding {n k m : ℕ} (μ : Mixture n k)
    (f : Fin m → BetweenConstraint n) (L : Fin m → ℝ)
    (h : ∀ j, let t := f j
              let A := mass μ (anchorQuery t.first t.middle)
              let B := mass μ (anchorQuery t.middle t.first)
              let C := mass μ (anchorQuery t.middle t.last)
              let D := mass μ (anchorQuery t.last t.middle)
              let E := mass μ (firstQuery t)
              let F := mass μ (lastQuery t)
              9 - (2*A + 4*B + 3*C + 4*E + 5*F) ≤ 2 * L j ∨
              8 - (A + 3*B + 3*C + D + 4*E + 4*F) ≤ 2 * L j) :
    ∃ r : Ranking n, ∑ j, bit (¬ Between r (f j)) ≤ ∑ j, L j := by
  sorry

theorem uniform_rounding {n k m : ℕ} (μ : Mixture n k)
    (f : Fin m → BetweenConstraint n) (ε c : ℝ)
    (h : ∀ j, let t := f j
              1/2 - ε ≤ mass μ (anchorQuery t.first t.middle) ∧
              1/2 - ε ≤ mass μ (anchorQuery t.middle t.first) ∧
              1/2 - ε ≤ mass μ (anchorQuery t.middle t.last) ∧
              1/2 - ε ≤ mass μ (firstQuery t) ∧
              1/2 - ε ≤ mass μ (lastQuery t))
    (hc : c = 9 ∨ (c = 8 ∧ ∀ j, 1/2 - ε ≤ mass μ (anchorQuery (f j).last (f j).middle))) :
    ∃ r : Ranking n, ∑ j, bit (¬ Between r (f j)) ≤ (m : ℝ) * (c * ε) := by
  sorry

theorem constant_gap {n k m : ℕ} (μ : Mixture n k) (f : Fin m → BetweenConstraint n)
    (hm : 0 < m) (ε c : ℝ) (hε : c * ε < 1/48)
    (h : ∀ j, let t := f j
              1/2 - ε ≤ mass μ (anchorQuery t.first t.middle) ∧
              1/2 - ε ≤ mass μ (anchorQuery t.middle t.first) ∧
              1/2 - ε ≤ mass μ (anchorQuery t.middle t.last) ∧
              1/2 - ε ≤ mass μ (firstQuery t) ∧
              1/2 - ε ≤ mass μ (lastQuery t))
    (hc : c = 9 ∨ (c = 8 ∧ ∀ j, 1/2 - ε ≤ mass μ (anchorQuery (f j).last (f j).middle))) :
    ∃ r : Ranking n, ∑ j, bit (¬ Between r (f j)) < (m : ℝ) / 48 := by
  sorry

end ExpectedSubtreesChallenge
