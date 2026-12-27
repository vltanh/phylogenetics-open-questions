module

public import OutgroupRestriction.BridgeDefs
public import OutgroupRestriction.Marked
public import OutgroupRestriction.Profile
public import OutgroupRestriction.Graph

set_option autoImplicit false

@[expose] public section

namespace OutgroupRestrictionProof
open OutgroupRestriction Finset

/-- `thm:marked`. Project all queries through a common outgroup. -/
theorem marked_queries {L M V : Type*} [DecidableEq L] (S : Finset L) (k : ℕ)
    (F G : Finset L → M) (o : L) (root : L → M → V) (ho : o ∈ S)
    (obs : Agree S (k + 2) F G) :
    Agree (S.erase o) (k + 1) (anchored o root F) (anchored o root G) := by
  intro Y ys size q
  have sub := insert_subset ho (ys.trans (erase_subset o S))
  have c := card_insert_le o Y
  have low := card_le_card (subset_insert o Y)
  unfold anchored
  rw [obs _ sub (by omega) (by omega)]

/-- `thm:marked`. The restrictions containing a common eligible leaf suffice
under the normalized rooted inputs and ordinary arity theorem. -/
theorem marked_family {L M V R : Type*} [DecidableEq L] (S : Finset L) (k : ℕ)
    (F G : Finset L → M) (o : L) (root : L → M → V) (attach : L → V → M)
    (cut : V → Finset L → Prop) (count : V → ℕ) (probe : Card L V → L → Finset L)
    (cards : V → L → Card L V) (read : V → Finset L → R) (inside : Card L V → Finset L → R)
    (eligible : M → Prop) (fo : eligible (F S)) (go : eligible (G S))
    (restore : ∀ v, eligible v → attach o (root o v) = v)
    (level : 2 ≤ k) (ho : o ∈ S) (size : 3 ≤ S.card)
    (obs : Agree (S.erase o) (k + 1) (anchored o root F) (anchored o root G))
    (input : RootedInputs (S.erase o) k (anchored o root F) (anchored o root G)
      cut count probe cards)
    (nest : OrdinaryNesting (S.erase o) k (anchored o root F) (anchored o root G)
      cut cards read inside)
    (arity : OrdinaryArity (S.erase o) k (anchored o root F) (anchored o root G) cut read) :
    F S = G S := by
  obtain ⟨test,graft,geom⟩ := input
  have dec := marked_transfer (S.erase o) k _ _ cut count probe cards read inside level
    (by rw [card_erase_of_mem ho]; omega) obs test graft geom nest arity
  unfold anchored at dec
  rw [insert_erase ho] at dec
  exact (marked_inverse (attach o) (root o) eligible restore _ _ fo go).mp dec

/-- `thm:local`. Matching bounded restrictions force matching eligibility. -/
theorem common_sources {L M : Type*} [DecidableEq L] (S : Finset L) (k : ℕ)
    (F G : Finset L → M) (o : L) (eligible : M → L → Prop) (ho : o ∈ S)
    (size : 3 ≤ S.card) (level : 2 ≤ k) (obs : Agree S (k + 2) F G)
    (hf : EligibilityLaws S k o eligible F) (hg : EligibilityLaws S k o eligible G) :
    eligible (F S) o ↔ eligible (G S) o := by
  have a := local_from_branches S o k (fun T => eligible (F T) o) ho hf.1 hf.2
  have b := local_from_branches S o k (fun T => eligible (G T) o) ho hg.1 hg.2
  rw [a,b]
  have exact_card (U : Finset L) (us : U ⊆ S) (uc : U.card = queryArity S.card k) :
      F U = G U := by
    unfold queryArity at uc
    exact obs U us (by omega) (by omega)
  constructor
  · intro h U us ou uc
    rw [← exact_card U us uc]
    exact h U us ou uc
  intro h U us ou uc
  rw [exact_card U us uc]
  exact h U us ou uc

/-- `thm:transfer`. The reduction on restriction systems, with ordinary simple
rooted encoding separated from the graph inputs. -/
theorem semi_transfer {L M V R B I : Type*} [DecidableEq L] (X : Finset L) (k : ℕ)
    (F G : Finset L → M) (split : M → Finset L → Prop) (eligible : M → L → Prop)
    (root : L → M → V) (attach : L → V → M) (cut : V → Finset L → Prop)
    (count : V → ℕ) (probe : Card L V → L → Finset L) (cards : V → L → Card L V)
    (read : V → Finset L → R) (inside : Card L V → Finset L → R)
    (retics : M → ℕ) (profile : M → Profile L B I)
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
      RootedInputs (S.erase o) k (anchored o root F) (anchored o root G) cut count probe cards)
    (restriction : ∀ S ⊆ X, k + 3 ≤ S.card → ∀ o ∈ S, eligible (F S) o → eligible (G S) o →
      OrdinaryNesting (S.erase o) k (anchored o root F) (anchored o root G) cut cards read inside)
    (ordinary : ∀ S ⊆ X, k + 3 ≤ S.card → ∀ o ∈ S, eligible (F S) o → eligible (G S) o →
      OrdinaryArity (S.erase o) k (anchored o root F) (anchored o root G) cut read)
    (terminal : ∀ S ⊆ X, k + 3 ≤ S.card → ¬ InteriorSplit S (F S) split →
      ¬ InteriorSplit S (G S) split → (∀ o ∈ S, ¬ eligible (F S) o) →
      (∀ o ∈ S, ¬ eligible (G S) o) →
      TerminalLaws S F retics profile ∧ TerminalLaws S G retics profile ∧
      (SameProfile (profile (F S)) (profile (G S)) → F S = G S)) :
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
      exact marked_family S k F G o root attach cut count probe cards read inside
        (fun v => eligible v o) fo go (restore o) level ho (by omega)
        (marked_queries S k F G o root ho obs) (directed S sx n o ho fo go)
        (restriction S sx n o ho fo go) (ordinary S sx n o ho fo go)
    obtain ⟨tf,tg,unique⟩ := terminal S sx n hs ht
      (fun o ho f => exists_o ⟨o,ho,f⟩) (fun o ho g => exists_o ⟨o,ho,(el o ho).mpr g⟩)
    apply unique
    apply terminal_profile S F G retics profile (by omega) tf tg
    · intro x hx
      exact congrArg retics (ih _ (erase_ssubset hx) ((erase_subset x S).trans sx)
        (by rw [card_erase_of_mem hx]; omega))
    exact fun Y ys eq => four Y ys (by omega) eq.le

/-- `thm:transfer`. A bounded-level family excludes higher-level competitors
when every such level has a small witnessing restriction. -/
theorem exclude_higher {L M : Type*} (X : Finset L) (k : ℕ)
    (F G : Finset L → M) (lev : M → ℕ)
    (obs : Agree X (k + 2) F G) (bound : ∀ T ⊆ X, 2 ≤ T.card → lev (F T) ≤ k)
    (witness : k < lev (G X) →
      ∃ T ⊆ X, 2 ≤ T.card ∧ T.card ≤ k + 1 ∧ k < lev (G T)) :
    lev (G X) ≤ k := by
  by_contra! h
  obtain ⟨T,t,n,q,l⟩ := witness h
  rw [← obs T t n (by omega)] at l
  exact (bound T t n).not_gt l

end OutgroupRestrictionProof
