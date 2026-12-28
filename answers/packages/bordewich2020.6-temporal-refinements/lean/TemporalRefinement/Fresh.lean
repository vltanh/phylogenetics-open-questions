module

public import TemporalRefinement.Splice

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {G H : Graph} {p q : ℕ → V} {s v w r : V} {A B : Finset Arc}

variable {F : Finset V} {i a : ℕ}


theorem fresh_right (F : Finset V) : ∃ f : ℕ → V, Function.Injective f ∧
    (∀ i, f i ∉ F) ∧ ∀ i j, Sum.inl j ≠ f i := by
  let val : V → ℕ := Sum.elim id id
  let n := F.sup val
  refine ⟨fun i => Sum.inr (n + 1 + i),?_,?_,?_⟩
  · intro i j he
    exact Nat.add_left_cancel (Sum.inr.inj he)
  · intro i hi
    have hle : n+1+i ≤ n := le_sup (f := val) hi
    omega
  exact fun i j => Sum.inl_ne_inr

theorem prepare (hm : Move m P x D) (hq : Set.InjOn q P.taxa)
    (hf : Disjoint (P.taxa.image q) F) : ∃ p r, Set.InjOn p (P.taxa.erase x) ∧
    (r = q x ↔ D.card = 1) ∧ (r ≠ q x → r ∉ P.taxa.image q) ∧
    (∀ i ∈ P.taxa.erase x, i ∉ D → q i = p i) ∧
    Disjoint ((P.taxa.erase x).image p) (F ∪ rim q D x r) ∧
    Disjoint (rim q D x r) F ∧
    ∀ j, Sum.inl j ∈ (P.taxa.erase x).image p ∪ rim q D x r → Sum.inl j ∈ P.taxa.image q := by
  obtain ⟨f,hinj,hout,hright⟩ := fresh_right (F ∪ P.taxa.image q)
  let p (i : ℕ) := if i ∈ D then f i else q i
  let r := if D.card = 1 then q x else f x
  have pD (i : ℕ) (hi : i ∈ D) : p i = f i := ite_eq_left hi
  have pn (i : ℕ) (hi : i ∉ D) : p i = q i := ite_eq_right hi
  have hfresh (i j : ℕ) (hj : j ∈ P.taxa) : f i ≠ q j :=
    fun he => hout i (mem_union_right _ (mem_image.mpr ⟨j,hj,he.symm⟩))
  have dich : r = q x ∨ r = f x := by unfold r;split <;> simp
  have rimrule (v : V) (hv : v ∈ rim q D x r) : v = f x ∨
      (∃ i ∈ insert x D, i ∈ P.taxa ∧ v = q i) := by
    rcases mem_insert.mp hv with he | h
    · rcases dich with hq' | hq'
      · exact Or.inr ⟨x,mem_insert_self _ _,hm.live,he.trans hq'⟩
      exact Or.inl (he.trans hq')
    rcases mem_insert.mp h with he | he
    · exact Or.inr ⟨x,mem_insert_self _ _,hm.live,he⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact Or.inr ⟨i,mem_insert_of_mem hi,(mem_erase.mp (hm.inside hi)).2,rfl⟩
  refine ⟨p,r,?_,?_,?_,fun i _ hi => (pn i hi).symm,?_,?_,?_⟩
  · intro i hi j hj hij
    have hi' := (mem_erase.mp hi).2
    have hj' := (mem_erase.mp hj).2
    by_cases hd : i ∈ D
    · rw [pD _ hd] at hij
      by_cases he : j ∈ D
      · exact hinj (hij.trans (pD _ he))
      exact (hfresh _ _ hj' (hij.trans (pn _ he))).elim
    rw [pn _ hd] at hij
    by_cases he : j ∈ D
    · exact (hfresh _ _ hi' ((pD _ he).symm.trans hij.symm)).elim
    exact hq hi' hj' (hij.trans (pn _ he))
  · constructor
    · intro he
      by_contra hn
      exact hfresh _ _ hm.live ((show r = f x from ite_eq_right hn).symm.trans he)
    exact fun he => ite_eq_left he
  · intro hn he
    obtain ⟨i,hi,he'⟩ := mem_image.mp he
    exact hfresh _ _ hi ((dich.resolve_left hn).symm.trans he'.symm)
  · apply disjoint_left.mpr
    intro v hv hg
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨hix,hi'⟩ := mem_erase.mp hi
    rcases mem_union.mp hg with he | he
    · by_cases hd : i ∈ D
      · rw [pD _ hd] at he
        exact hout i (mem_union_left _ he)
      rw [pn _ hd] at he
      exact disjoint_left.mp hf (mem_image_of_mem _ hi') he
    rcases rimrule _ he with heq | ⟨j,hj,hj',heq⟩
    · by_cases hd : i ∈ D
      · exact hix (hinj ((pD _ hd).symm.trans heq))
      exact hfresh _ _ hi' (heq.symm.trans (pn _ hd))
    by_cases hd : i ∈ D
    · exact hfresh _ _ hj' ((pD _ hd).symm.trans heq)
    have h := hq hi' hj' ((pn _ hd).symm.trans heq)
    rcases mem_insert.mp hj with hq | hq
    · exact hix (h.trans hq)
    exact hd (h.symm ▸ hq)
  · apply disjoint_left.mpr
    intro v hv hf'
    rcases rimrule _ hv with he | ⟨i,_,hi,he⟩
    · exact hout x (mem_union_left _ (he ▸ hf'))
    exact disjoint_left.mp hf (mem_image.mpr ⟨i,hi,he.symm⟩) hf'
  intro j hj
  rcases mem_union.mp hj with ho | ho
  · obtain ⟨i,hi,he⟩ := mem_image.mp ho
    by_cases hd : i ∈ D
    · exact (hright i j (he.symm.trans (pD _ hd))).elim
    exact mem_image.mpr ⟨i,(mem_erase.mp hi).2,(pn _ hd).symm.trans he⟩
  rcases rimrule _ ho with he | ⟨i,_,hi,he⟩
  · exact (hright x j he).elim
  exact mem_image.mpr ⟨i,hi,he.symm⟩

end TemporalRefinement
