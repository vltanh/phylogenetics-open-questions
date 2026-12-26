import Mathlib

open scoped BigOperators

namespace QuartetCertificatesChallenge

noncomputable section

attribute [local instance] Classical.propDecidable

structure Phylogeny (V X : Type) [Fintype V] where
  graph : SimpleGraph V
  isTree : graph.IsTree
  leaf : X → V
  uniqueLabels : Function.Injective leaf
  degreeOne_iff : ∀ v, ((Finset.univ : Finset V).filter (graph.Adj v)).card = 1 ↔
    ∃ x, leaf x = v
  binary : ∀ v, ((Finset.univ : Finset V).filter (graph.Adj v)).card = 1 ∨
    ((Finset.univ : Finset V).filter (graph.Adj v)).card = 3

def geodesicallyClosed {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, ∀ p : G.Walk v w, p.IsPath → ∀ u ∈ p.support, u ∈ S

def span {V X : Type} [Fintype V] (T : Phylogeny V X) (A : Finset X) : Set V :=
  {v | ∃ a ∈ A, ∃ b ∈ A, ∃ p : T.graph.Walk (T.leaf a) (T.leaf b),
    p.IsPath ∧ v ∈ p.support}

def paired {V X : Type} [Fintype V] [DecidableEq X]
    (T : Phylogeny V X) (a b c d : X) : Prop :=
  Disjoint (span T {a,b}) (span T {c,d})

def agrees {V W X : Type} [Fintype V] [Fintype W] [DecidableEq X]
    (T : Phylogeny V X) (U : Phylogeny W X) (A : Finset X) : Prop :=
  ∀ a b c d : X, ({a,b,c,d} : Finset X).card = 4 → ({a,b,c,d} : Finset X) ⊆ A →
    (paired T a b c d ↔ paired U a b c d)

def packed {V W X : Type} [Fintype V] [Fintype W] [DecidableEq X]
    (T : Phylogeny V X) (U : Phylogeny W X) (P : Finset (Finset X)) : Prop :=
  (∀ Q ∈ P, Q.card = 4 ∧ ¬ agrees T U Q) ∧
    ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint (span T A) (span T B)

def connectedAfter {V : Type} (G : SimpleGraph V) (removed : Finset (Sym2 V))
    (u v : V) : Prop :=
  ∃ p : G.Walk u v, p.IsPath ∧ ∀ e ∈ p.edges, e ∉ removed

def cutsIntoAgreement {V W X : Type} [Fintype V] [Fintype W] [DecidableEq X]
    (T : Phylogeny V X) (U : Phylogeny W X) (removed : Finset (Sym2 V)) : Prop :=
  ∀ A : Finset X, A.card = 4 →
    (∀ a ∈ A, ∀ b ∈ A, connectedAfter T.graph removed (T.leaf a) (T.leaf b)) →
    agrees T U A

theorem packing_le_agreement_cuts {V W X : Type}
    [Fintype V] [Fintype W] [DecidableEq X]
    (T : Phylogeny V X) (U : Phylogeny W X) (P : Finset (Finset X))
    (removed : Finset (Sym2 V)) (hP : packed T U P)
    (hcut : cutsIntoAgreement T U removed) :
    P.card ≤ removed.card := by
  sorry

def topAt {V : Type} (G : SimpleGraph V) (root top : V) (A : Set V) : Prop :=
  top ∈ A ∧ ∀ v ∈ A, G.dist root top ≤ G.dist root v

theorem overlaps_deepest_top {V : Type} (G : SimpleGraph V) (tree : G.IsTree)
    (root topA topB : V) (A B : Set V)
    (hA : geodesicallyClosed G A) (hB : geodesicallyClosed G B)
    (pA : topAt G root topA A) (pB : topAt G root topB B)
    (order : G.dist root topB ≤ G.dist root topA)
    (overlap : ∃ v, v ∈ A ∧ v ∈ B) :
    topA ∈ B := by
  sorry

def pairwiseDisjoint {I V : Type} (family : I → Set V) (indices : Finset I) : Prop :=
  ∀ a ∈ indices, ∀ b ∈ indices, a ≠ b → Disjoint (family a) (family b)

theorem greedy_exchange {I V : Type} [DecidableEq I]
    (family : I → Set V) (pool : Finset I) (i : I) (hi : i ∈ pool)
    (point : V) (inI : point ∈ family i)
    (meet : ∀ j ∈ pool, ¬ Disjoint (family i) (family j) → point ∈ family j)
    (best : Finset I) (hbest : best ⊆ pool ∧ pairwiseDisjoint family best)
    (maximal : ∀ candidate ⊆ pool, pairwiseDisjoint family candidate → candidate.card ≤ best.card) :
    ∃ next : Finset I, next ⊆ pool ∧ pairwiseDisjoint family next ∧
      next.card = best.card ∧ i ∈ next := by
  sorry

def mast {V X : Type} [Fintype V] [Fintype X] [DecidableEq X]
    (T U : Phylogeny V X) : ℕ :=
  ((Finset.univ : Finset X).powerset.filter (agrees T U)).sup Finset.card

def leafStep {V X : Type} [Fintype V] [Fintype X] [DecidableEq X]
    (T U : Phylogeny V X) : Prop :=
  (∃ x : X, agrees T U (Finset.univ.erase x)) ∧ ¬ agrees T U Finset.univ

def follows {V X : Type} [Fintype V] [Fintype X] [DecidableEq X] :
    Phylogeny V X → Phylogeny V X → List (Phylogeny V X) → Prop
  | T, U, [] => agrees T U Finset.univ
  | T, U, next :: rest => leafStep T next ∧ follows next U rest

def singleLeafDistance {V X : Type} [Fintype V] [Fintype X] [DecidableEq X]
    (T U : Phylogeny V X) : ℕ :=
  sInf {k | ∃ moves : List (Phylogeny V X), follows T U moves ∧ moves.length = k}

theorem leaf_sequence_lower {V X : Type} [Fintype V] [Fintype X] [DecidableEq X]
    (T U : Phylogeny V X) (moves : List (Phylogeny V X)) (h : follows T U moves) :
    Fintype.card X - mast T U ≤ moves.length := by
  sorry

theorem leaf_sequence_exists {V X : Type} [Fintype V] [Fintype X] [DecidableEq X]
    (T U : Phylogeny V X) (hx : 3 ≤ Fintype.card X)
    (A : Finset X) (hA : agrees T U A) (three : 3 ≤ A.card) :
    ∃ moves : List (Phylogeny V X), follows T U moves ∧ moves.length ≤ Fintype.card X - A.card := by
  sorry

theorem single_leaf_distance_eq {V X : Type} [Fintype V] [Fintype X] [DecidableEq X]
    (T U : Phylogeny V X) (h : 3 ≤ Fintype.card X) :
    singleLeafDistance T U = Fintype.card X - mast T U := by
  sorry

theorem certificate_consequences (lower tbr spr upper : ℕ)
    (h₁ : lower ≤ tbr) (h₂ : tbr ≤ spr) (h₃ : spr ≤ upper) :
    (upper ≤ 2 * lower → upper ≤ 2 * tbr ∧ upper ≤ 2 * spr) ∧
      (upper = lower → tbr = lower ∧ spr = lower) := by
  sorry

end

end QuartetCertificatesChallenge
