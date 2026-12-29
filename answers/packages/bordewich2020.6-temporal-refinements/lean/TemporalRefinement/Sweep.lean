module

public import TemporalRefinement.Pieces

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}

variable {R : Row} {W : Finset ℕ} {p q : Selection}


theorem leastAt_spec (h : A.Nonempty) (f : ℕ → ℕ) :
    leastAt A f ∈ A ∧ ∀ i ∈ A, f (leastAt A f) ≤ f i := by
  rw [leastAt,dite_eq_left h]
  exact (exists_min_image A f h).choose_spec

theorem sweep_less (hg : ∀ A ∈ R, p A ∈ A) (ha : A ∈ rising t x f R p) :
    (∑ B ∈ R, (upper f B (advance t x f p A B)).card) <
      ∑ B ∈ R, (upper f B (p B)).card := by
  obtain ⟨ha,hh⟩ := mem_filter.mp ha
  have hv := (mem_filter.mp (leastAt_spec hh f).1).2.1
  have hlt : (upper f A (advance t x f p A A)).card < (upper f A (p A)).card := by
    rw [advance,Function.update_self]
    apply card_lt_card
    constructor
    · intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,hv.le.trans (mem_filter.mp hi).2⟩
    intro hsub
    exact not_le_of_gt hv (mem_filter.mp
      (hsub (mem_filter.mpr ⟨hg _ ha,le_refl _⟩))).2
  apply sum_lt_sum _ ⟨_,ha,hlt⟩
  intro B _
  by_cases he : B = A
  · subst B
    exact hlt.le
  rw [advance,Function.update_of_ne he]

theorem sweep_finds (hp : good P) (hr : Reduced P) (h : Chart P S f)
    (hs : R ⊆ pieces S f x) (hw : W ⊆ P.taxa.erase x)
    (hq : ∀ A ∈ R, q A ∈ A) (hits : ∀ t ∈ P.rows, hit t x (marks W R q))
    (hg : ∀ A ∈ R, p A ∈ A) (hle : ∀ A ∈ R, f (p A) ≤ f (q A))
    (k : ℕ) (hk : (∑ A ∈ R, (upper f A (p A)).card) < k) :
    ∃ D, sweep P x W R f k p = some D ∧ D ⊆ P.taxa.erase x ∧
      D.card ≤ W.card + R.card ∧ ∀ t ∈ P.rows, hit t x D := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    by_cases hm : (uncovered P x W R p).Nonempty
    · let t := chooseOne _ hm
      have ht : t ∈ uncovered P x W R p := (exists_min_image _ OrderCode.key hm).choose_spec.1
      obtain ⟨ht',hno⟩ := mem_filter.mp ht
      obtain ⟨y,hy,hy'⟩ := hits _ ht'
      have hyW : y ∉ W := fun he => hno ⟨_,mem_union_left _ he,hy'⟩
      obtain ⟨A,ha,hqy⟩ := mem_image.mp ((mem_union.mp hy).resolve_left hyW)
      have hgain : q A ∈ gains t x f p A := by
        refine mem_filter.mpr ⟨hq _ ha,lt_of_le_of_ne (hle _ ha) ?_,hqy.symm ▸ hy'⟩
        intro he
        obtain ⟨B,hb,hsub,_⟩ := piece_origin (hs ha)
        have he' := h.unique hr hb (hsub (hg _ ha)) (hsub (hq _ ha)) he
        exact hno ⟨_,mem_union_right _ (mem_image_of_mem _ ha),
          (he'.trans hqy).symm ▸ hy'⟩
      have ha' : A ∈ rising t x f R p := mem_filter.mpr ⟨ha,⟨_,hgain⟩⟩
      have hn : (rising t x f R p).Nonempty := ⟨_,ha'⟩
      have heq : chooseOne _ hn = A :=
        card_le_one_iff.mp (h.unique_rise hp hs hg ht)
          (exists_min_image _ OrderCode.key hn).choose_spec.1 ha'
      have next := leastAt_spec (show (gains t x f p A).Nonempty from ⟨_,hgain⟩) f
      have live (B : Finset ℕ) (hb : B ∈ R) : advance t x f p A B ∈ B := by
        by_cases he : B = A
        · subst B
          rw [advance,Function.update_self]
          exact (mem_filter.mp next.1).1
        rw [advance,Function.update_of_ne he]
        exact hg _ hb
      have weak (B : Finset ℕ) (hb : B ∈ R) : f (advance t x f p A B) ≤ f (q B) := by
        by_cases he : B = A
        · subst B
          rw [advance,Function.update_self]
          exact next.2 _ hgain
        rw [advance,Function.update_of_ne he]
        exact hle _ hb
      have hlt := sweep_less hg ha'
      rw [sweep,dite_eq_left hm]
      change ∃ D, (if ha'' : (rising t x f R p).Nonempty then
        sweep P x W R f k (advance t x f p (chooseOne _ ha'')) else none) = some D ∧ _
      rw [dite_eq_left hn,heq]
      exact ih live weak (by omega)
    rw [sweep,dite_eq_right hm]
    refine ⟨_,rfl,union_subset hw ?_,(card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _),?_⟩
    · intro y hy
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hy
      exact h.piece_live (hs ha) (hg _ ha)
    intro t ht
    by_contra hh
    exact hm ⟨_,mem_filter.mpr ⟨ht,hh⟩⟩

end TemporalRefinement
