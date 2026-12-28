module

public import TemporalRefinement.Forced

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}


theorem clash_pair {u : Link × Link} (hu : u ∈ clashes P E) :
    (u.1 ∈ E ∧ u.2 ∈ E) ∧ u.1 ≠ u.2 ∧
    ∃ t ∈ P.rows, ∃ C ∈ t, breaks C u.1 ∧ breaks C u.2 :=
  ⟨mem_product.mp (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩

theorem clash_empty (h : ¬ (clashes P E).Nonempty) : SparseCuts P E := by
  intro t ht C hc e he g hg hb hb'
  by_contra hn
  exact h ⟨(e,g),mem_filter.mpr ⟨mem_product.mpr ⟨he,hg⟩,hn,t,ht,C,hc,hb,hb'⟩⟩

theorem overlaps (h : SparseCuts P T) {u : Link × Link} (hu : u ∈ clashes P E) :
    (((E.erase u.1).erase u.2) \ T).card < (E \ T).card := by
  obtain ⟨⟨he,hg⟩,hn,t,ht,C,hc,hb,hb'⟩ := clash_pair hu
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro e he
    obtain ⟨hi,ho⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨(mem_erase.mp (mem_erase.mp hi).2).2,ho⟩
  intro hh
  have he' : u.1 ∈ T := by
    by_contra hf
    exact (mem_erase.mp (mem_erase.mp
      (mem_sdiff.mp (hh (mem_sdiff.mpr ⟨he,hf⟩))).1).2).1 rfl
  have hg' : u.2 ∈ T := by
    by_contra hf
    exact (mem_erase.mp (mem_sdiff.mp (hh (mem_sdiff.mpr ⟨hg,hf⟩))).1).1 rfl
  exact hn (h _ ht _ hc _ he' _ hg' hb hb')

theorem separated (P : Profile) (n : ℕ) (h : E.card ≤ n) :
    separate P n E ⊆ E ∧ SparseCuts P (separate P n E) ∧
      ∀ T, SparseCuts P T → E.card ≤ (separate P n E).card + 2*(E \ T).card := by
  induction n generalizing E with
  | zero =>
    rw [separate]
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    subst E
    exact ⟨Subset.rfl,fun _ _ _ _ _ he => (notMem_empty _ he).elim,by simp⟩
  | succ n ih =>
    rw [separate]
    by_cases hu : (clashes P E).Nonempty
    · rw [dite_eq_left hu]
      let a := chooseOne _ hu
      have ha : a ∈ clashes P E := (exists_min_image _ OrderCode.key hu).choose_spec.1
      obtain ⟨⟨hl,hr⟩,hne,_⟩ := clash_pair ha
      let E' := (E.erase a.1).erase a.2
      have he : E'.card = E.card - 2 := by
        unfold E'
        rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hr⟩),card_erase_of_mem hl]
        omega
      obtain ⟨hi,hc,hh⟩ := ih (E := E') (by omega)
      refine ⟨hi.trans ((erase_subset _ _).trans (erase_subset _ _)),hc,?_⟩
      intro T ht
      have hl : (E' \ T).card < (E \ T).card := overlaps ht ha
      have hh' := hh _ ht
      change E.card ≤ (separate P n E').card + _
      omega
    rw [dite_eq_right hu]
    exact ⟨Subset.rfl,clash_empty hu,fun _ _ => Nat.le_add_right _ _⟩

end TemporalRefinement
