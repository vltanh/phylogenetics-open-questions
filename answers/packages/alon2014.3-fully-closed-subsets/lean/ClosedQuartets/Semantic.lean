module

public import ClosedQuartets.Support

@[expose] public section

namespace ClosedQuartets

theorem other_ne (r : Resolution) : r.other ≠ r := by cases r <;> decide

theorem quartet_other_ne (q : Quartet) : q.other ≠ q := by
  intro heq
  have h := congrArg Quartet.resolution heq
  exact other_ne q.resolution h

/-- At most one topology on a support is displayed by a concrete tree.  This uses the
strict pair-cost comparison, not an assumed uniqueness axiom. -/
theorem displayed_same_support_unique {T : BTree} {q r : Quartet}
    (hq : Displays T q) (hr : Displays T r) (hs : q.support = r.support) : q = r := by
  have hres : q.resolution = r.resolution := by
    by_contra hne
    have hqr := hq.2.2 r.resolution (Ne.symm hne)
    have hrq := hr.2.2 q.resolution hne
    rw [← hs] at hrq
    omega
  cases q
  cases r
  cases hs
  cases hres
  rfl

/-- Every topology on an unused support can occur in a completion. -/
theorem new_support_completion (background : SlimCompatibilityTheorem)
    {X : Finset ℕ} {Q : Finset Quartet} {q : Quartet}
    (hX : X.Nonempty) (hQ : Admissible X Q) (hslack : Slack Q)
    (hq : ValidQuartet q) (hqX : q.support ⊆ X)
    (hnew : ∀ r ∈ Q, r.support ≠ q.support) :
    ∃ T : BTree, TreeOn T X ∧ (∀ r ∈ Q, Displays T r) ∧ Displays T q := by
  have hadd : Admissible X (insert q Q) := by
    intro r hr
    rcases Finset.mem_insert.mp hr with heq | hrQ
    · subst r
      exact ⟨hq, hqX⟩
    · exact hQ r hrQ
  obtain ⟨T, hT, hdisplay⟩ := background X (insert q Q) hX hadd
    (insert_slim hQ hslack hq hnew)
  exact ⟨T, hT, fun r hr => hdisplay r (Finset.mem_insert_of_mem hr),
    hdisplay q (Finset.mem_insert_self q Q)⟩

/-- Full semantic closure, relative only to the explicitly named published background theorem.
Every missing quartet is refuted by an actual binary tree completion. -/
theorem slack_closed (background : SlimCompatibilityTheorem)
    {X : Finset ℕ} {Q : Finset Quartet}
    (hX : X.Nonempty) (hQ : Admissible X Q) (hslack : Slack Q) : ClosedOn X Q := by
  intro q hq hqX
  constructor
  · intro hinfer
    by_contra hnot
    by_cases hseen : ∃ r ∈ Q, r.support = q.support
    · obtain ⟨r, hrQ, hrs⟩ := hseen
      obtain ⟨T, hT, hdisplay⟩ := background X Q hX hQ (slack_implies_slim hQ hslack)
      have heq := displayed_same_support_unique (hdisplay r hrQ) (hinfer T hT hdisplay) hrs
      exact hnot (heq ▸ hrQ)
    · have hnew : ∀ r ∈ Q, r.support ≠ q.other.support := by
        intro r hrQ heq
        exact hseen ⟨r, hrQ, heq⟩
      have hqo : ValidQuartet q.other := hq
      obtain ⟨T, hT, hdisplay, hother⟩ := new_support_completion background hX hQ hslack
        hqo hqX hnew
      have heq := displayed_same_support_unique hother (hinfer T hT hdisplay) rfl
      exact quartet_other_ne q heq
  · intro hqQ T _ hdisplay
    exact hdisplay q hqQ

/-- Closure is hereditary under the support criterion. -/
theorem slack_all_subsets_closed (background : SlimCompatibilityTheorem)
    {X : Finset ℕ} {Q : Finset Quartet}
    (hX : X.Nonempty) (hQ : Admissible X Q) (hslack : Slack Q) :
    ∀ R ⊆ Q, ClosedOn X R := by
  intro R hRQ
  exact slack_closed background hX (admissible_mono hRQ hQ) (slack_mono hRQ hslack)

/-- The exact finite implication used for the stronger random-support threshold. -/
theorem local_slack_closed (background : SlimCompatibilityTheorem)
    {X : Finset ℕ} {Q : Finset Quartet} {k : ℕ}
    (hX : X.Nonempty) (hQ : Admissible X Q) (hslack : SlackUpTo Q k) :
    SmallClosed X Q k := by
  intro R hRQ hRk
  apply slack_closed background hX (admissible_mono hRQ hQ)
  intro S hSR htwo
  exact hslack S (hSR.trans hRQ) htwo ((Finset.card_le_card hSR).trans hRk)

/-- This is the finite, topology-level upgrade of ASY Theorem 6.3. -/
theorem source_small_closed (background : SlimCompatibilityTheorem)
    {X : Finset ℕ} {Q : Finset Quartet} {k : ℕ}
    (hX : X.Nonempty) (hQ : Admissible X Q)
    (hsep : Separated Q) (htf : TwofoldUpTo Q k) : SmallClosed X Q k := by
  intro R hRQ hRk
  exact slack_closed background hX (admissible_mono hRQ hQ)
    (source_support_slack hQ hsep htf hRQ hRk)

end ClosedQuartets
