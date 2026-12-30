module

public import OutgroupRestriction.Lift
public import OutgroupRestriction.BridgeDefs

set_option autoImplicit false

@[expose] public section

namespace OutgroupRestrictionProof
open OutgroupRestriction Finset

/-- `lem:nested`. Equality at a clipped arity implies equality at all smaller
legal arities if each restriction can be restricted again. -/
theorem nested_agreement {L V : Type*} [DecidableEq L] (X : Finset L)
    (q : ℕ) (F G : Finset L → V)
    (nested : ∀ S ⊆ X, ∀ T ⊆ S, 2 ≤ T.card → F S = G S → F T = G T)
    (fixed : ∀ S ⊆ X, S.card = min q X.card → F S = G S) :
    Agree X q F G := by
  intro T ht lt qt
  obtain ⟨S,ts,sx,eq⟩ := exists_subsuperset_card_eq ht
    (le_min qt (card_le_card ht)) (min_le_right q X.card)
  exact nested _ sx _ ts lt (fixed _ sx eq)

/-- `lem:cuts`. A cut test against all triples depends only on the triple data. -/
theorem common_cuts {L V : Type*} [DecidableEq L] (X S : Finset L)
    (F G : Finset L → V) (cut : V → Finset L → Prop)
    (sx : S ⊆ X) (small : Agree X 3 F G)
    (hf : CutTest S F cut) (hg : CutTest S G cut) :
    ∀ A ⊂ S, 2 ≤ A.card → (cut (F S) A ↔ cut (G S) A) := by
  intro A ha size
  rw [hf A ha size,hg A ha size]
  have card (a b c : L) (ab : a ≠ b) : 2 ≤ ({a,b,c} : Finset L).card := by
    exact one_lt_card.mpr ⟨a,by simp,b,by simp,ab⟩
  have obs (a : L) (ha' : a ∈ A) (b : L) (hb' : b ∈ A) (ab : a ≠ b)
      (c : L) (hc : c ∈ S) : F {a,b,c} = G {a,b,c} := by
    apply small _ _ (card a b c ab) card_le_three
    exact insert_subset (sx (ha.1 ha')) (insert_subset (sx (ha.1 hb'))
      (singleton_subset_iff.mpr (sx hc)))
  constructor
  · intro h a aa b bb ab c cc ca
    rw [← obs a aa b bb ab c cc]
    exact h a aa b bb ab c cc ca
  intro h a aa b bb ab c cc ca
  rw [obs a aa b bb ab c cc]
  exact h a aa b bb ab c cc ca

/-- `lem:nested`. Ordinary encoding at the stated arity gives the simple
deletion implication by nested ordinary restriction. -/
theorem ordinary_to_deletions {L V R : Type*} (X : Finset L) (k : ℕ)
    (F G : Finset L → V) (cut : V → Finset L → Prop) (cards : V → L → Card L V)
    (read : V → Finset L → R) (inside : Card L V → Finset L → R)
    (nested : ∀ S ⊆ X, k + 2 ≤ S.card → ¬ HasSplit S (F S) cut →
      ¬ HasSplit S (G S) cut → ∀ T ⊆ S, T.card = k + 1 → ∀ x ∈ S, x ∉ T →
        read (F S) T = inside (cards (F S) x) T ∧ read (G S) T = inside (cards (G S) x) T)
    (encoding : ∀ S ⊆ X, k + 2 ≤ S.card → ¬ HasSplit S (F S) cut →
      ¬ HasSplit S (G S) cut →
      (∀ T ⊆ S, T.card = k + 1 → read (F S) T = read (G S) T) → F S = G S) :
    OrdinaryEncoding X k F G cut cards := by
  intro S sx size fs gs obs
  apply encoding S sx size fs gs
  intro T ts ct
  have sub : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨ts,fun h => by
    have := congrArg Finset.card h
    omega⟩
  obtain ⟨x,hx,xt⟩ := exists_of_ssubset sub
  obtain ⟨f,g⟩ := nested S sx size fs gs T ts ct x hx xt
  rw [f,g,obs x hx]

/-- `thm:marked`. Transfer ordinary simple encoding to the entire normalized
rooted family, given the cut test, bridge grafting and simple-piece facts. -/
theorem marked_transfer {L V R : Type*} [DecidableEq L] (X : Finset L) (k : ℕ)
    (F G : Finset L → V) (cut : V → Finset L → Prop)
    (count : V → ℕ) (probe : Card L V → L → Finset L)
    (cards : V → L → Card L V) (read : V → Finset L → R) (inside : Card L V → Finset L → R)
    (level : 2 ≤ k) (n : 2 ≤ X.card)
    (queries : Agree X (k + 1) F G)
    (test : ∀ S ⊆ X, k + 2 ≤ S.card → CutTest S F cut ∧ CutTest S G cut)
    (graft : ∀ S ⊆ X, ∀ A ⊂ S, 2 ≤ A.card → ∀ a ∈ A,
      cut (F S) A → cut (G S) A → F A = G A →
      F (insert a (S \ A)) = G (insert a (S \ A)) → F S = G S)
    (geometry : ∀ S ⊆ X, k + 2 ≤ S.card → ¬ HasSplit S (F S) cut →
      ¬ HasSplit S (G S) cut → SimpleCards S k count probe cards F ∧
        SimpleCards S k count probe cards G)
    (nest : OrdinaryNesting X k F G cut cards read inside)
    (arity : OrdinaryArity X k F G cut read) :
    F X = G X := by
  have ordinary := ordinary_to_deletions X k F G cut cards read inside nest arity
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
    obtain ⟨⟨fd,fp,fm⟩,gd,_,gm⟩ := geometry S sx large split ns
    apply ordinary S sx large split ns
    apply lift_cards S k count probe _ _ (by omega) large fd gd fp
    intro x hx
    rw [fm x hx,gm x hx]
    exact ih _ (erase_ssubset hx) ((erase_subset x S).trans sx)
      (by rw [card_erase_of_mem hx]; omega)

end OutgroupRestrictionProof
