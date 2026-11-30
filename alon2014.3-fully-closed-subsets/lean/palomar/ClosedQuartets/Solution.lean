module

public import ClosedQuartets.Main

@[expose] public section

namespace ClosedQuartetsChallenge

open ClosedQuartets

theorem four_union_ge_five {A B : Finset ℕ}
    (hA : A.card = 4) (hB : B.card = 4) (hne : A ≠ B) : 5 ≤ (A ∪ B).card := by
  exact ClosedQuartets.four_union_ge_five hA hB hne

theorem local_slack_iff_no_bad {Q : Finset Quartet} {k : ℕ} :
    SlackUpTo Q k ↔ ¬BadSupport Q k := by
  exact ClosedQuartets.local_slack_iff_no_bad 

theorem slack_implies_slim {X : Finset ℕ} {Q : Finset Quartet}
    (hQ : Admissible X Q) (hslack : Slack Q) : Slim Q := by
  exact ClosedQuartets.slack_implies_slim hQ hslack

theorem insert_slim {X : Finset ℕ} {Q : Finset Quartet} {q : Quartet}
    (hQ : Admissible X Q) (hslack : Slack Q) (hq : ValidQuartet q)
    (hnew : ∀ r ∈ Q, r.support ≠ q.support) : Slim (insert q Q) := by
  exact ClosedQuartets.insert_slim hQ hslack hq hnew

theorem source_support_slack {X : Finset ℕ} {Q R : Finset Quartet} {k : ℕ}
    (hQ : Admissible X Q) (hsep : Separated Q) (htf : TwofoldUpTo Q k)
    (hRQ : R ⊆ Q) (hRk : R.card ≤ k) : Slack R := by
  exact ClosedQuartets.source_support_slack hQ hsep htf hRQ hRk

theorem displayed_same_support_unique {T : BTree} {q r : Quartet}
    (hq : Displays T q) (hr : Displays T r) (hs : q.support = r.support) : q = r := by
  exact ClosedQuartets.displayed_same_support_unique hq hr hs

theorem new_support_completion (background : SlimCompatibilityTheorem)
    {X : Finset ℕ} {Q : Finset Quartet} {q : Quartet}
    (hX : X.Nonempty) (hQ : Admissible X Q) (hslack : Slack Q)
    (hq : ValidQuartet q) (hqX : q.support ⊆ X)
    (hnew : ∀ r ∈ Q, r.support ≠ q.support) :
    ∃ T : BTree, TreeOn T X ∧ (∀ r ∈ Q, Displays T r) ∧ Displays T q := by
  exact ClosedQuartets.new_support_completion background hX hQ hslack hq hqX hnew

theorem slack_closed (background : SlimCompatibilityTheorem)
    {X : Finset ℕ} {Q : Finset Quartet}
    (hX : X.Nonempty) (hQ : Admissible X Q) (hslack : Slack Q) : ClosedOn X Q := by
  exact ClosedQuartets.slack_closed background hX hQ hslack

theorem slack_all_subsets_closed (background : SlimCompatibilityTheorem)
    {X : Finset ℕ} {Q : Finset Quartet}
    (hX : X.Nonempty) (hQ : Admissible X Q) (hslack : Slack Q) :
    ∀ R ⊆ Q, ClosedOn X R := by
  exact ClosedQuartets.slack_all_subsets_closed background hX hQ hslack

theorem local_slack_closed (background : SlimCompatibilityTheorem)
    {X : Finset ℕ} {Q : Finset Quartet} {k : ℕ}
    (hX : X.Nonempty) (hQ : Admissible X Q) (hslack : SlackUpTo Q k) :
    SmallClosed X Q k := by
  exact ClosedQuartets.local_slack_closed background hX hQ hslack

theorem source_small_closed (background : SlimCompatibilityTheorem)
    {X : Finset ℕ} {Q : Finset Quartet} {k : ℕ}
    (hX : X.Nonempty) (hQ : Admissible X Q)
    (hsep : Separated Q) (htf : TwofoldUpTo Q k) : SmallClosed X Q k := by
  exact ClosedQuartets.source_small_closed background hX hQ hsep htf

theorem bounded_step_stagnates {X : Finset ℕ} {Q R : Finset Quartet} {k : ℕ}
    (hclosed : SmallClosed X Q k) (hstep : BoundedStep X k Q R) : R = Q := by
  exact ClosedQuartets.bounded_step_stagnates hclosed hstep

theorem bounded_chain_stagnates {X : Finset ℕ} {Q R : Finset Quartet} {k : ℕ}
    (hclosed : SmallClosed X Q k)
    (hchain : Relation.ReflTransGen (BoundedStep X k) Q R) : R = Q := by
  exact ClosedQuartets.bounded_chain_stagnates hclosed hchain

theorem upgrade_source_witness (background : SlimCompatibilityTheorem)
    {X : Finset ℕ} {m k : ℕ} {b : ℚ}
    (hX : X.Nonempty) (source : SourceWitness X m k b) : ClosedWitness X m k b := by
  exact ClosedQuartets.upgrade_source_witness background hX source

end ClosedQuartetsChallenge
