module

public import Mathlib

/-! Independent challenge. Semantic targets explicitly take the published
Grünewald theorem as a hypothesis. No custom axiom is declared. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace ClosedQuartets

/-- The three resolutions of an increasingly ordered four-element support. -/
inductive Resolution where
  | ab_cd
  | ac_bd
  | ad_bc
  deriving DecidableEq, Fintype, Repr

/-- A fixed cyclic choice of a different resolution. -/
def Resolution.other : Resolution → Resolution
  | .ab_cd => .ac_bd
  | .ac_bd => .ad_bc
  | .ad_bc => .ab_cd

/-- Canonical support plus one of its three resolutions; invalid supports are excluded by
`ValidQuartet` rather than hidden in proof-valued structure fields. -/
structure Quartet where
  support : Finset ℕ
  resolution : Resolution
  deriving DecidableEq, Repr

/-- A resolved quartet has exactly four distinct support labels. -/
def ValidQuartet (q : Quartet) : Prop := q.support.card = 4

/-- Preserve the support and cycle to a different resolution. -/
def Quartet.other (q : Quartet) : Quartet :=
  ⟨q.support, q.resolution.other⟩

/-- A concrete finite binary tree, rooted at a subdivided edge in unrooted applications. -/
inductive BTree where
  | leaf : ℕ → BTree
  | fork : BTree → BTree → BTree
  deriving DecidableEq, Repr

/-- The finite set of leaf labels appearing in the tree. -/
def BTree.leaves : BTree → Finset ℕ
  | .leaf x => {x}
  | .fork l r => l.leaves ∪ r.leaves

/-- Every leaf label occurs once; the two child subtrees have disjoint labels. -/
def BTree.valid : BTree → Prop
  | .leaf _ => True
  | .fork l r => l.valid ∧ r.valid ∧ Disjoint l.leaves r.leaves

/-- All subtree leaf sets, including the root and leaf clusters. -/
def BTree.clusters : BTree → Finset (Finset ℕ)
  | .leaf x => {{x}}
  | .fork l r => insert (l.leaves ∪ r.leaves) (l.clusters ∪ r.clusters)

/-- A valid concrete binary tree whose leaf set is exactly the ambient set. -/
def TreeOn (T : BTree) (X : Finset ℕ) : Prop := T.valid ∧ T.leaves = X

/-- Count subtree edges separating the two leaves; the root cluster contributes zero. -/
def BTree.distance (T : BTree) (a b : ℕ) : ℕ :=
  (T.clusters.filter (fun C => (a ∈ C ∧ b ∉ C) ∨ (b ∈ C ∧ a ∉ C))).card

/-- The four labels of a valid support in increasing order.  `getD` makes the definition total;
all semantic uses require exactly four labels, so its fallback is never used there. -/
def label (S : Finset ℕ) (i : ℕ) : ℕ := (S.sort (· ≤ ·)).getD i 0

/-- Sum the two within-pair distances for a proposed resolution of the sorted support. -/
def pairCost (T : BTree) (S : Finset ℕ) : Resolution → ℕ
  | .ab_cd => T.distance (label S 0) (label S 1) + T.distance (label S 2) (label S 3)
  | .ac_bd => T.distance (label S 0) (label S 2) + T.distance (label S 1) (label S 3)
  | .ad_bc => T.distance (label S 0) (label S 3) + T.distance (label S 1) (label S 2)

/-- Standard strict four-point display: the proposed resolution has the unique least pair sum. -/
def Displays (T : BTree) (q : Quartet) : Prop :=
  ValidQuartet q ∧ q.support ⊆ T.leaves ∧
    ∀ r : Resolution, r ≠ q.resolution →
      pairCost T q.support q.resolution < pairCost T q.support r

instance (T : BTree) (q : Quartet) : Decidable (Displays T q) := by
  unfold Displays ValidQuartet
  infer_instance

/-- Union of all supports in a quartet family. -/
def cover (Q : Finset Quartet) : Finset ℕ := Q.biUnion Quartet.support

/-- Every member is a valid quartet whose support is contained in the ambient taxon set. -/
def Admissible (X : Finset ℕ) (Q : Finset Quartet) : Prop :=
  ∀ q ∈ Q, ValidQuartet q ∧ q.support ⊆ X

/-- Every nonempty subfamily has nonnegative quartet excess: at least its size plus three taxa. -/
def Slim (Q : Finset Quartet) : Prop :=
  ∀ S ⊆ Q, S.Nonempty → S.card + 3 ≤ (cover S).card

/-- Positive excess for each nonsingleton subfamily.  Singleton quartets have excess zero. -/
def Slack (Q : Finset Quartet) : Prop :=
  ∀ S ⊆ Q, 2 ≤ S.card → S.card + 4 ≤ (cover S).card

/-- Positive excess for every nonsingleton subfamily of size at most the local threshold. -/
def SlackUpTo (Q : Finset Quartet) (k : ℕ) : Prop :=
  ∀ S ⊆ Q, 2 ≤ S.card → S.card ≤ k → S.card + 4 ≤ (cover S).card

/-- The exact finite obstruction to local positive excess. -/
def BadSupport (Q : Finset Quartet) (k : ℕ) : Prop :=
  ∃ S ⊆ Q, 2 ≤ S.card ∧ S.card ≤ k ∧ (cover S).card ≤ S.card + 3

/-- Distinct input quartets have supports meeting in at most two taxa. -/
def Separated (Q : Finset Quartet) : Prop :=
  ∀ q ∈ Q, ∀ r ∈ Q, q ≠ r → (q.support ∩ r.support).card ≤ 2

/-- Every nonempty subfamily up to the local threshold covers more than twice its size. -/
def TwofoldUpTo (Q : Finset Quartet) (k : ℕ) : Prop :=
  ∀ S ⊆ Q, S.Nonempty → S.card ≤ k → 2 * S.card < (cover S).card

/-- Semantic implication over all concrete binary completions on the ambient taxon set. -/
def Infers (X : Finset ℕ) (Q : Finset Quartet) (q : Quartet) : Prop :=
  ∀ T : BTree, TreeOn T X → (∀ r ∈ Q, Displays T r) → Displays T q

/-- The semantically implied valid quartets on the ambient taxa are exactly the input. -/
def ClosedOn (X : Finset ℕ) (Q : Finset Quartet) : Prop :=
  ∀ q : Quartet, ValidQuartet q → q.support ⊆ X → (Infers X Q q ↔ q ∈ Q)

/-- Every subfamily up to the local threshold is semantically closed. -/
def SmallClosed (X : Finset ℕ) (Q : Finset Quartet) (k : ℕ) : Prop :=
  ∀ R ⊆ Q, R.card ≤ k → ClosedOn X R

/-- Explicit cited input, not a theorem asserted by this package: the quartet case of
Grünewald's published slim-compatibility theorem plus extension by unconstrained taxa. -/
def SlimCompatibilityTheorem : Prop :=
  ∀ (X : Finset ℕ) (Q : Finset Quartet), X.Nonempty → Admissible X Q → Slim Q →
    ∃ T : BTree, TreeOn T X ∧ ∀ q ∈ Q, Displays T q

/-- One sound inference with at most `k` premises.  Premises and conclusion use the actual
tree-display semantics above, not a chosen list of inference rules. -/
def BoundedStep (X : Finset ℕ) (k : ℕ) (Q R : Finset Quartet) : Prop :=
  ∃ S ⊆ Q, S.card ≤ k ∧ ∃ q : Quartet,
    ValidQuartet q ∧ q.support ⊆ X ∧ Infers X S q ∧ R = insert q Q

/-- Number of input quartets displayed by a concrete tree. -/
def quartetScore (T : BTree) (Q : Finset Quartet) : ℕ :=
  (Q.filter (Displays T)).card

/-- Uniform rational upper bound on the fraction of the input displayed by any ambient tree. -/
def ScoreBound (X : Finset ℕ) (Q : Finset Quartet) (b : ℚ) : Prop :=
  ∀ T : BTree, TreeOn T X → (quartetScore T Q : ℚ) ≤ b * (Q.card : ℚ)

/-- Finite form of the properties established together by the ASY probabilistic argument. -/
def SourceWitness (X : Finset ℕ) (m k : ℕ) (b : ℚ) : Prop :=
  ∃ Q : Finset Quartet, Q.card = m ∧ Admissible X Q ∧ Separated Q ∧
    TwofoldUpTo Q k ∧ ScoreBound X Q b

/-- A finite witness with the same cardinality and score bound, and full local closure. -/
def ClosedWitness (X : Finset ℕ) (m k : ℕ) (b : ℚ) : Prop :=
  ∃ Q : Finset Quartet, Q.card = m ∧ Admissible X Q ∧ SmallClosed X Q k ∧
    ScoreBound X Q b

end ClosedQuartets
-- END SHARED DEFINITIONS

namespace ClosedQuartetsChallenge

open ClosedQuartets

theorem four_union_ge_five {A B : Finset ℕ}
    (hA : A.card = 4) (hB : B.card = 4) (hne : A ≠ B) : 5 ≤ (A ∪ B).card := by
  sorry

theorem local_slack_iff_no_bad {Q : Finset Quartet} {k : ℕ} :
    SlackUpTo Q k ↔ ¬BadSupport Q k := by
  sorry

theorem slack_implies_slim {X : Finset ℕ} {Q : Finset Quartet}
    (hQ : Admissible X Q) (hslack : Slack Q) : Slim Q := by
  sorry

theorem insert_slim {X : Finset ℕ} {Q : Finset Quartet} {q : Quartet}
    (hQ : Admissible X Q) (hslack : Slack Q) (hq : ValidQuartet q)
    (hnew : ∀ r ∈ Q, r.support ≠ q.support) : Slim (insert q Q) := by
  sorry

theorem source_support_slack {X : Finset ℕ} {Q R : Finset Quartet} {k : ℕ}
    (hQ : Admissible X Q) (hsep : Separated Q) (htf : TwofoldUpTo Q k)
    (hRQ : R ⊆ Q) (hRk : R.card ≤ k) : Slack R := by
  sorry

theorem displayed_same_support_unique {T : BTree} {q r : Quartet}
    (hq : Displays T q) (hr : Displays T r) (hs : q.support = r.support) : q = r := by
  sorry

theorem new_support_completion (background : SlimCompatibilityTheorem)
    {X : Finset ℕ} {Q : Finset Quartet} {q : Quartet}
    (hX : X.Nonempty) (hQ : Admissible X Q) (hslack : Slack Q)
    (hq : ValidQuartet q) (hqX : q.support ⊆ X)
    (hnew : ∀ r ∈ Q, r.support ≠ q.support) :
    ∃ T : BTree, TreeOn T X ∧ (∀ r ∈ Q, Displays T r) ∧ Displays T q := by
  sorry

theorem slack_closed (background : SlimCompatibilityTheorem)
    {X : Finset ℕ} {Q : Finset Quartet}
    (hX : X.Nonempty) (hQ : Admissible X Q) (hslack : Slack Q) : ClosedOn X Q := by
  sorry

theorem slack_all_subsets_closed (background : SlimCompatibilityTheorem)
    {X : Finset ℕ} {Q : Finset Quartet}
    (hX : X.Nonempty) (hQ : Admissible X Q) (hslack : Slack Q) :
    ∀ R ⊆ Q, ClosedOn X R := by
  sorry

theorem local_slack_closed (background : SlimCompatibilityTheorem)
    {X : Finset ℕ} {Q : Finset Quartet} {k : ℕ}
    (hX : X.Nonempty) (hQ : Admissible X Q) (hslack : SlackUpTo Q k) :
    SmallClosed X Q k := by
  sorry

theorem source_small_closed (background : SlimCompatibilityTheorem)
    {X : Finset ℕ} {Q : Finset Quartet} {k : ℕ}
    (hX : X.Nonempty) (hQ : Admissible X Q)
    (hsep : Separated Q) (htf : TwofoldUpTo Q k) : SmallClosed X Q k := by
  sorry

theorem bounded_step_stagnates {X : Finset ℕ} {Q R : Finset Quartet} {k : ℕ}
    (hclosed : SmallClosed X Q k) (hstep : BoundedStep X k Q R) : R = Q := by
  sorry

theorem bounded_chain_stagnates {X : Finset ℕ} {Q R : Finset Quartet} {k : ℕ}
    (hclosed : SmallClosed X Q k)
    (hchain : Relation.ReflTransGen (BoundedStep X k) Q R) : R = Q := by
  sorry

theorem upgrade_source_witness (background : SlimCompatibilityTheorem)
    {X : Finset ℕ} {m k : ℕ} {b : ℚ}
    (hX : X.Nonempty) (source : SourceWitness X m k b) : ClosedWitness X m k b := by
  sorry

end ClosedQuartetsChallenge
