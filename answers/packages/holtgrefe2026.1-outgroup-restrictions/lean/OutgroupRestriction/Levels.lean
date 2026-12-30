module

public import OutgroupRestriction.Frame
public import OutgroupRestriction.Bridge

set_option autoImplicit false

@[expose] public section

namespace OutgroupRestrictionProof
open OutgroupRestriction Finset

/-- `thm:general`. Observe only the nets retaining the chosen mark,
at the clipped arity. -/
theorem anchored_transfer {L M V R B : Type*} [DecidableEq L] (S : Finset L) (o : L)
    (k : ℕ) (F G : Finset L → M) (eligible : M → L → Prop)
    (root : L → M → V) (attach : L → V → M) (cut : V → Finset L → Prop)
    (count : V → ℕ) (cuts : V → Finset (Finset L)) (path : V → L → L → Slots L B)
    (cards : V → L → Decorated L V B) (read : V → Finset L → R)
    (inside : Decorated L V B → Finset L → R)
    (level : 2 ≤ k) (size : 3 ≤ S.card) (ho : o ∈ S)
    (fo : eligible (F S) o) (go : eligible (G S) o)
    (restore : ∀ v, eligible v o → attach o (root o v) = v)
    (queries : ∀ T ⊆ S.erase o, T.card = min (k + 1) (S.erase o).card →
      F (insert o T) = G (insert o T))
    (directed : DeckInput (S.erase o) k (anchored o root F) (anchored o root G)
        cut count cuts path cards read inside)
    (ordinary : OrdinaryArity (S.erase o) k (anchored o root F) (anchored o root G) cut read) :
    F S = G S := by
  obtain ⟨nest,tests,graft,geom⟩ := directed
  have sz := card_erase_of_mem ho
  have dec := arbitrary_marked (S.erase o) k _ _ cut count cuts path cards read inside
    level (by omega) nest (fun T ts ct => congrArg (root o) (queries T ts ct))
    tests graft geom ordinary
  unfold anchored at dec
  rw [insert_erase ho] at dec
  exact (marked_inverse (attach o) (root o) (fun v => eligible v o)
    restore _ _ fo go).mp dec

/-- `thm:alltransfer`. Conditional reduction at arbitrary level, with
the ordinary rooted encoding hypothesis separated from the graph inputs. -/
theorem general_transfer {L M V R B : Type*} [DecidableEq L] (X : Finset L) (k : ℕ)
    (F G : Finset L → M) (split : M → Finset L → Prop) (eligible : M → L → Prop)
    (root : L → M → V) (attach : L → V → M) (cut : V → Finset L → Prop)
    (count : V → ℕ) (cuts : V → Finset (Finset L)) (path : V → L → L → Slots L B)
    (cards : V → L → Decorated L V B) (read : V → Finset L → R)
    (inside : Decorated L V B → Finset L → R)
    (level : 2 ≤ k) (size : 2 ≤ X.card)
    (nested : ∀ S ⊆ X, ∀ T ⊆ S, 2 ≤ T.card → F S = G S → F T = G T)
    (fixed : ∀ S ⊆ X, S.card = min (k + 2) X.card → F S = G S)
    (tree : ∀ S ⊆ X, k + 3 ≤ S.card → Agree S 4 F G →
      ∀ A ⊆ S, 2 ≤ A.card → 2 ≤ (S \ A).card → (split (F S) A ↔ split (G S) A))
    (splice : ∀ S ⊆ X, ∀ A ⊆ S, 2 ≤ A.card → 2 ≤ (S \ A).card →
      ∀ a ∈ A, ∀ b ∈ S \ A, split (F S) A → split (G S) A →
      F (insert b A) = G (insert b A) → F (insert a (S \ A)) = G (insert a (S \ A)) →
      F S = G S)
    (source : ∀ S ⊆ X, k + 3 ≤ S.card → ∀ o ∈ S,
      EligibilityLaws S k o eligible F ∧ EligibilityLaws S k o eligible G)
    (restore : ∀ o v, eligible v o → attach o (root o v) = v)
    (directed : ∀ S ⊆ X, k + 3 ≤ S.card → ∀ o ∈ S, eligible (F S) o → eligible (G S) o →
      DeckInput (S.erase o) k (anchored o root F) (anchored o root G)
        cut count cuts path cards read inside)
    (terminal : ∀ S ⊆ X, k + 3 ≤ S.card → ¬ InteriorSplit S (F S) split →
      ¬ InteriorSplit S (G S) split → (∀ o ∈ S, ¬ eligible (F S) o) →
      (∀ o ∈ S, ¬ eligible (G S) o) → Agree S (k + 2) F G →
      FrameLaws S k False (fun T => F T = G T) (F S = G S))
    (ordinary : ∀ S ⊆ X, k + 3 ≤ S.card → ∀ o ∈ S, eligible (F S) o → eligible (G S) o →
      OrdinaryArity (S.erase o) k (anchored o root F) (anchored o root G) cut read) :
    F X = G X := by
  have queries := nested_agreement X (k + 2) F G nested fixed
  suffices ∀ S ⊆ X, 2 ≤ S.card → F S = G S from this _ (Subset.refl _) size
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro sx ns
    by_cases small : S.card ≤ k + 2
    · exact queries S sx ns small
    have n : k + 3 ≤ S.card := by omega
    have obs : Agree S (k + 2) F G :=
      fun T ts nt q => queries T (ts.trans sx) nt q
    have four : Agree S 4 F G := fun T ts nt q => obs T ts nt (by omega)
    have same := tree S sx n four
    by_cases hs : InteriorSplit S (F S) split
    · obtain ⟨A,asub,na,nb,h⟩ := hs
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
      obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (S \ A).card by omega)
      have get (T : Finset L) (sub : T ⊆ S) (nt : 2 ≤ T.card) (lt : T.card < S.card) :
          F T = G T :=
        ih T (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun h => lt.ne (congrArg card h)⟩)
          (sub.trans sx) nt
      have total := card_sdiff_add_card_eq_card asub
      apply splice S sx A asub na nb a ha b hb h ((same A asub na nb).mp h)
      · have ca := card_insert_of_notMem (mem_sdiff.mp hb).2
        exact get _ (insert_subset (mem_sdiff.mp hb).1 asub) (by omega) (by omega)
      have cb := card_insert_of_notMem (show a ∉ S \ A by simp [ha])
      exact get _ (insert_subset (asub ha) sdiff_subset) (by omega) (by omega)
    have ht : ¬ InteriorSplit S (G S) split := by
      rintro ⟨A,asub,na,nb,h⟩
      exact hs ⟨A,asub,na,nb,(same A asub na nb).mpr h⟩
    have el (o : L) (ho : o ∈ S) : eligible (F S) o ↔ eligible (G S) o := by
      obtain ⟨f,g⟩ := source S sx n o ho
      exact common_sources S k F G o eligible ho (by omega) level obs f g
    by_cases exists_o : ∃ o ∈ S, eligible (F S) o
    · obtain ⟨o,ho,fo⟩ := exists_o
      have go := (el o ho).mp fo
      apply anchored_transfer S o k F G eligible root attach cut count cuts path cards
        read inside level (by omega) ho fo go (restore o) _ (directed S sx n o ho fo go)
        (ordinary S sx n o ho fo go)
      intro T ts ct
      have c := card_insert_le o T
      have low := card_le_card (subset_insert o T)
      have sz := card_erase_of_mem ho
      exact obs _ (insert_subset ho (ts.trans (erase_subset o S))) (by omega) (by omega)
    have law := terminal S sx n hs ht
      (fun o ho f => exists_o ⟨o,ho,f⟩) (fun o ho g => exists_o ⟨o,ho,(el o ho).mpr g⟩) obs
    exact frame_recovery S k (k + 2) False _ _ (by omega) level (by omega) (.inl le_rfl)
      (fun U us nu q => obs U us (by omega) q) law

/-- `thm:alllevels`. The reduced rooted bound from generator data
and the ordinary low-rank theorem. -/
theorem all_reduced {L V R B : Type*} [DecidableEq L] (X : Finset L) (k : ℕ)
    (F G : Finset L → V) (cut : V → Finset L → Prop)
    (count : V → ℕ) (cuts : V → Finset (Finset L)) (path : V → L → L → Slots L B)
    (cards : V → L → Decorated L V B) (read : V → Finset L → R)
    (inside : Decorated L V B → Finset L → R) (level : 2 ≤ k) (size : 2 ≤ X.card)
    (fixed : ∀ S ⊆ X, S.card = min (k + 1) X.card → F S = G S)
    (input : DeckInput X k F G cut count cuts path cards read inside)
    (simple : SimpleInput X k F G cut count read) :
    F X = G X := by
  obtain ⟨nest,tests,graft,geom⟩ := input
  exact arbitrary_marked X k F G cut count cuts path cards read inside level size
    nest fixed tests graft geom (rooted_arity X k F G cut count read level simple)

/-- `thm:alllevels`. The all-level mixed bound from the graph and
generator hypotheses, including the low-rank ordinary trinet result. -/
theorem all_levels {L M V R B : Type*} [DecidableEq L] (X : Finset L) (k : ℕ)
    (F G : Finset L → M) (split : M → Finset L → Prop) (eligible : M → L → Prop)
    (root : L → M → V) (attach : L → V → M) (cut : V → Finset L → Prop)
    (count : V → ℕ) (cuts : V → Finset (Finset L)) (path : V → L → L → Slots L B)
    (cards : V → L → Decorated L V B) (read : V → Finset L → R)
    (inside : Decorated L V B → Finset L → R)
    (level : 2 ≤ k) (size : 2 ≤ X.card)
    (nested : ∀ S ⊆ X, ∀ T ⊆ S, 2 ≤ T.card → F S = G S → F T = G T)
    (fixed : ∀ S ⊆ X, S.card = min (k + 2) X.card → F S = G S)
    (tree : ∀ S ⊆ X, k + 3 ≤ S.card → Agree S 4 F G →
      ∀ A ⊆ S, 2 ≤ A.card → 2 ≤ (S \ A).card → (split (F S) A ↔ split (G S) A))
    (splice : ∀ S ⊆ X, ∀ A ⊆ S, 2 ≤ A.card → 2 ≤ (S \ A).card →
      ∀ a ∈ A, ∀ b ∈ S \ A, split (F S) A → split (G S) A →
      F (insert b A) = G (insert b A) → F (insert a (S \ A)) = G (insert a (S \ A)) →
      F S = G S)
    (source : ∀ S ⊆ X, k + 3 ≤ S.card → ∀ o ∈ S,
      EligibilityLaws S k o eligible F ∧ EligibilityLaws S k o eligible G)
    (restore : ∀ o v, eligible v o → attach o (root o v) = v)
    (directed : ∀ S ⊆ X, k + 3 ≤ S.card → ∀ o ∈ S, eligible (F S) o → eligible (G S) o →
      DeckInput (S.erase o) k (anchored o root F) (anchored o root G)
        cut count cuts path cards read inside)
    (terminal : ∀ S ⊆ X, k + 3 ≤ S.card → ¬ InteriorSplit S (F S) split →
      ¬ InteriorSplit S (G S) split → (∀ o ∈ S, ¬ eligible (F S) o) →
      (∀ o ∈ S, ¬ eligible (G S) o) → Agree S (k + 2) F G →
      FrameLaws S k False (fun T => F T = G T) (F S = G S))
    (simple : ∀ S ⊆ X, k + 3 ≤ S.card → ∀ o ∈ S, eligible (F S) o → eligible (G S) o →
      SimpleInput (S.erase o) k (anchored o root F) (anchored o root G) cut count read) :
    F X = G X := by
  apply general_transfer X k F G split eligible root attach cut count cuts path cards
    read inside level size nested fixed tree splice source restore directed terminal
  intro S sx n o ho fo go
  exact rooted_arity _ _ _ _ cut count read level (simple S sx n o ho fo go)

end OutgroupRestrictionProof
