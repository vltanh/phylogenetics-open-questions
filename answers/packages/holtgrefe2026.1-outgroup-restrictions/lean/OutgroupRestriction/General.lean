module

public import OutgroupRestriction.Words
public import OutgroupRestriction.Marked

set_option autoImplicit false

@[expose] public section

namespace OutgroupRestrictionProof
open OutgroupRestriction Finset

/-- `thm:general`. Transfer at any level with ordinary arity at least
the level plus one, assuming the cut, charge and two-leaf path laws. -/
theorem arbitrary_marked {L V B R : Type*} [DecidableEq L] (X : Finset L) (k : ℕ)
    (F G : Finset L → V) (cut : V → Finset L → Prop)
    (count : V → ℕ) (cuts : V → Finset (Finset L)) (path : V → L → L → Slots L B)
    (cards : V → L → Decorated L V B) (read : V → Finset L → R)
    (inside : Decorated L V B → Finset L → R)
    (level : 2 ≤ k) (n : 2 ≤ X.card)
    (nested : ∀ S ⊆ X, ∀ T ⊆ S, 2 ≤ T.card → F S = G S → F T = G T)
    (fixed : ∀ S ⊆ X, S.card = min (k + 1) X.card → F S = G S)
    (test : ∀ S ⊆ X, k + 2 ≤ S.card → CutTest S F cut ∧ CutTest S G cut)
    (graft : ∀ S ⊆ X, ∀ A ⊂ S, 2 ≤ A.card → ∀ a ∈ A,
      cut (F S) A → cut (G S) A → F A = G A →
      F (insert a (S \ A)) = G (insert a (S \ A)) → F S = G S)
    (geometry : ∀ S ⊆ X, k + 2 ≤ S.card → ¬ HasSplit S (F S) cut →
      ¬ HasSplit S (G S) cut → ∀ H, H = F ∨ H = G →
      (∃ f, DeckLaws S k (count (H S)) count cuts path (cards (H S)) f) ∧
      (∀ x ∈ S, (cards (H S) x).view = H (S.erase x)) ∧
      (∀ T ⊆ S, T.card = k + 1 → ∀ x ∈ S, x ∉ T →
        read (H S) T = inside (cards (H S) x) T))
    (arity : OrdinaryArity X k F G cut read) :
    F X = G X := by
  have queries := nested_agreement X (k + 1) F G nested fixed
  have tri : Agree X 3 F G := fun T ht lt qt => queries _ ht lt (by omega)
  suffices ∀ S ⊆ X, 2 ≤ S.card → F S = G S from this X (Subset.refl _) n
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro sx size
    by_cases small : S.card ≤ k + 1
    · exact queries _ sx size small
    have large : k + 2 ≤ S.card := by omega
    obtain ⟨t,u⟩ := test S sx large
    have same := common_cuts X S F G cut sx tri t u
    by_cases split : HasSplit S (F S) cut
    · obtain ⟨A,ha,na,hc⟩ := split
      obtain ⟨a,aa⟩ := card_pos.mp (show 0 < A.card by omega)
      apply graft S sx A ha na a aa hc ((same A ha na).mp hc) (ih A ha (ha.1.trans sx) na)
      have sub := insert_subset (ha.1 aa) (sdiff_subset (s:=S) (t:=A))
      have cn : (insert a (S \ A)).card = S.card - A.card + 1 := by
        rw [card_insert_of_notMem (by simp [aa]),card_sdiff_of_subset ha.1]
      have lt := card_lt_card ha
      exact ih _ (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun h => by
        have := congrArg Finset.card h
        omega⟩) (sub.trans sx) (by omega)
    have ns : ¬ HasSplit S (G S) cut := by
      rintro ⟨A,ha,na,h⟩
      exact split ⟨A,ha,na,(same A ha na).mpr h⟩
    obtain ⟨⟨f,fd⟩,fm,fn⟩ := geometry S sx large split ns F (.inl rfl)
    obtain ⟨⟨g,gd⟩,gm,gn⟩ := geometry S sx large split ns G (.inr rfl)
    have views (x : L) (hx : x ∈ S) :
        (cards (F S) x).view = (cards (G S) x).view := by
      rw [fm x hx,gm x hx]
      exact ih _ (erase_ssubset hx) ((erase_subset x S).trans sx)
        (by rw [card_erase_of_mem hx]; omega)
    have cards_eq := deck_unique _ _ _ _ _ _ _ _ _ _ _ large fd gd views
    apply arity S sx large split ns
    intro T ts ct
    have sub : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨ts,fun h => by
      have := congrArg Finset.card h
      omega⟩
    obtain ⟨x,hx,xt⟩ := exists_of_ssubset sub
    rw [fn T ts ct x hx xt,gn T ts ct x hx xt,cards_eq x hx]

end OutgroupRestrictionProof
