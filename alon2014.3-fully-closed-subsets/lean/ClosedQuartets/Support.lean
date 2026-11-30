module

public import ClosedQuartets.Defs

@[expose] public section

namespace ClosedQuartets

@[simp] theorem cover_empty : cover ∅ = ∅ := by simp [cover]

@[simp] theorem cover_singleton (q : Quartet) : cover {q} = q.support := by
  simp [cover]

@[simp] theorem cover_insert (q : Quartet) (Q : Finset Quartet) :
    cover (insert q Q) = q.support ∪ cover Q := by simp [cover]

@[simp] theorem cover_pair (q r : Quartet) : cover {q, r} = q.support ∪ r.support := by
  simp [cover]

theorem cover_mono {A B : Finset Quartet} (h : A ⊆ B) : cover A ⊆ cover B := by
  intro x hx
  obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨q, h hq, hxq⟩

theorem admissible_mono {X : Finset ℕ} {A B : Finset Quartet}
    (h : A ⊆ B) (hB : Admissible X B) : Admissible X A := by
  intro q hq
  exact hB q (h hq)

theorem slack_mono {A B : Finset Quartet} (h : A ⊆ B) (hB : Slack B) : Slack A := by
  intro S hS hcard
  exact hB S (hS.trans h) hcard

/-- Exact deterministic bad event used in the probability calculation. -/
theorem local_slack_iff_no_bad {Q : Finset Quartet} {k : ℕ} :
    SlackUpTo Q k ↔ ¬BadSupport Q k := by
  constructor
  · intro h hbad
    obtain ⟨S, hSQ, htwo, hSk, hsmall⟩ := hbad
    have := h S hSQ htwo hSk
    omega
  · intro h S hSQ htwo hSk
    by_contra hlarge
    have hsmall : (cover S).card ≤ S.card + 3 := by omega
    exact h ⟨S, hSQ, htwo, hSk, hsmall⟩

/-- Two distinct four-subsets cover at least five taxa. -/
theorem four_union_ge_five {A B : Finset ℕ}
    (hA : A.card = 4) (hB : B.card = 4) (hne : A ≠ B) : 5 ≤ (A ∪ B).card := by
  have hlt : A ⊂ A ∪ B := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
    intro heq
    have hBA : B ⊆ A := by
      rw [heq]
      exact Finset.subset_union_right
    have hsame : B = A := Finset.eq_of_subset_of_card_le hBA (by omega)
    exact hne hsame.symm
  have := Finset.card_lt_card hlt
  omega

/-- The positive-excess condition includes the usual slimness condition. -/
theorem slack_implies_slim {X : Finset ℕ} {Q : Finset Quartet}
    (hQ : Admissible X Q) (hslack : Slack Q) : Slim Q := by
  intro S hSQ hS
  by_cases htwo : 2 ≤ S.card
  · have := hslack S hSQ htwo
    omega
  · have hone : S.card = 1 := by
      have := Finset.card_pos.mpr hS
      omega
    obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hone
    have hq := (hQ q (hSQ (by simp))).1
    simpa [ValidQuartet] using hq.ge

/-- Main combinatorial lemma: any quartet on a new support can be adjoined while retaining
slimness.  The topology of the new quartet is unrestricted. -/
theorem insert_slim {X : Finset ℕ} {Q : Finset Quartet} {q : Quartet}
    (hQ : Admissible X Q) (hslack : Slack Q) (hq : ValidQuartet q)
    (hnew : ∀ r ∈ Q, r.support ≠ q.support) : Slim (insert q Q) := by
  intro S hS hSne
  by_cases hqS : q ∈ S
  · let R := S.erase q
    have hRQ : R ⊆ Q := by
      intro r hr
      have hrS := (Finset.mem_erase.mp hr).2
      have hrne := (Finset.mem_erase.mp hr).1
      rcases Finset.mem_insert.mp (hS hrS) with heq | hrQ
      · exact False.elim (hrne heq)
      · exact hrQ
    have hqR : q ∉ R := Finset.not_mem_erase q S
    have hdecomp : S = insert q R := (Finset.insert_erase hqS).symm
    have hcard : S.card = R.card + 1 := by rw [hdecomp, Finset.card_insert_of_notMem hqR]
    have hcover : cover S = q.support ∪ cover R := by rw [hdecomp, cover_insert]
    by_cases htwo : 2 ≤ R.card
    · have hlarge := hslack R hRQ htwo
      have hmono := Finset.card_le_card (Finset.subset_union_right : cover R ⊆ q.support ∪ cover R)
      rw [hcover]
      omega
    · by_cases hone : R.card = 1
      · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hone
        have hrQ : r ∈ Q := hRQ (by rw [hr]; simp)
        have hrvalid := (hQ r hrQ).1
        have hne : q.support ≠ r.support := Ne.symm (hnew r hrQ)
        have hfive := four_union_ge_five hq hrvalid hne
        rw [hcover, hr, cover_singleton]
        omega
      · have hzero : R.card = 0 := by omega
        have hempty : R = ∅ := Finset.card_eq_zero.mp hzero
        rw [hcover, hempty, cover_empty, Finset.union_empty]
        unfold ValidQuartet at hq
        omega
  · have hSQ : S ⊆ Q := by
      intro r hr
      rcases Finset.mem_insert.mp (hS hr) with heq | hrQ
      · subst r
        exact False.elim (hqS hr)
      · exact hrQ
    exact slack_implies_slim hQ hslack S hSQ hSne

/-- Twofold coverage and the absence of a shared triple imply positive excess for every
nonsingleton subfamily of size at most `k`. -/
theorem source_support_slack {X : Finset ℕ} {Q R : Finset Quartet} {k : ℕ}
    (hQ : Admissible X Q) (hsep : Separated Q) (htf : TwofoldUpTo Q k)
    (hRQ : R ⊆ Q) (hRk : R.card ≤ k) : Slack R := by
  intro S hSR htwo
  have hSQ : S ⊆ Q := hSR.trans hRQ
  by_cases hs : S.card = 2
  · obtain ⟨q, r, hne, hS⟩ := Finset.card_eq_two.mp hs
    have hqS : q ∈ S := by rw [hS]; simp
    have hrS : r ∈ S := by rw [hS]; simp
    have hqQ := hSQ hqS
    have hrQ := hSQ hrS
    have hqfour := (hQ q hqQ).1
    have hrfour := (hQ r hrQ).1
    have hinter := hsep q hqQ r hrQ hne
    have hsum := Finset.card_union_add_card_inter q.support r.support
    rw [hS, cover_pair]
    unfold ValidQuartet at hqfour hrfour
    have hpair : (q.support ∪ r.support).card ≥ 6 := by omega
    simpa [hne] using hpair
  · have hthree : 3 ≤ S.card := by omega
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSk : S.card ≤ k := (Finset.card_le_card hSR).trans hRk
    have hlarge := htf S hSQ hSne hSk
    omega

end ClosedQuartets
