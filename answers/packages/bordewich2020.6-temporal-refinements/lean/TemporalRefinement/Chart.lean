module

public import TemporalRefinement.Impurity
public import TemporalRefinement.Skeleton

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}


theorem repair_ok (hr : Reduced P) (h : Tracks P E) (n : ℕ) (hh : E.card ≤ n) :
    repair P n E ⊆ E ∧ Clean P (repair P n E) ∧
      ∀ T, Tracks P T → Clean P T → E.card ≤ (repair P n E).card + (defects P E \ T).card := by
  have empty (F : Links) (hh : Tracks P F) (he : ¬(obstructions P F).Nonempty) :
      Clean P F := by
    intro a b hd
    obtain ⟨ha,hb,_⟩ := hd.ends hh
    exact he ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hd⟩⟩
  induction n generalizing E with
  | zero =>
    rw [repair]
    refine ⟨Subset.rfl,?_,fun _ _ _ => Nat.le_add_right _ _⟩
    intro a b hd
    have := ends_cut h hd
    omega
  | succ n ih =>
    rw [repair]
    by_cases hu : (obstructions P E).Nonempty
    · rw [dite_eq_left hu]
      let key (e : Link) := toLex (level P e.2,Nat.pair e.1 e.2)
      let e := (exists_min_image _ key hu).choose
      have he : e ∈ obstructions P E ∧ ∀ g ∈ obstructions P E, key e ≤ key g :=
        (exists_min_image _ key hu).choose_spec
      have hd := (mem_filter.mp he.1).2
      let U := E.filter fun g => g.2 ≠ e.2
      have hl : U ⊆ E := filter_subset _ _
      have size : U.card + 1 = E.card := ends_cut h hd
      obtain ⟨hs,hc,hb⟩ := ih (h.sub hl) (by omega)
      refine ⟨hs.trans hl,hc,?_⟩
      intro T ht ht'
      have early (a b : ℕ) (ha : Dirty P E a b) : level P e.2 ≤ level P b := by
        obtain ⟨ha',hb,_⟩ := ha.ends h
        have aux := he.2 (a,b) (mem_filter.mpr ⟨mem_product.mpr ⟨ha',hb⟩,ha⟩)
        exact Prod.Lex.monotone_fst (key e) (key (a,b)) aux
      have hlt : (defects P U \ T).card < (defects P E \ T).card :=
        cut_reduces h hr ht ht' hd early
      have hq := hb T ht ht'
      change E.card ≤ (repair P n U).card + _
      omega
    rw [dite_eq_right hu]
    exact ⟨Subset.rfl,empty _ h hu,fun _ _ _ => Nat.le_add_right _ _⟩

theorem chart_exists (hr : Reduced P) : Chart P (chart P) (level P) := by
  let E := separate P (forced P).card (forced P)
  obtain ⟨hf,hs,_⟩ := separated P _ (le_refl (forced P).card)
  have he : Tracks P E := (forced_tracks P).sub hf
  obtain ⟨hi,hc,_⟩ := repair_ok hr he _ (le_refl _)
  exact chart_of_tracks hr (he.sub hi)
    (fun t ht C hd e he g hg => hs t ht C hd e (hi he) g (hi hg)) hc

theorem chart_estimate (hr : Reduced P) (ht : Tracks P T) (hs : SparseCuts P T)
    (hc : Clean P T) : (chart P).card ≤ (sinks P T).card + 5*(sinks P T).card^2 := by
  let E := separate P (forced P).card (forced P)
  let F := repair P E.card E
  obtain ⟨hf,hsp,hsb⟩ := separated P _ (le_refl (forced P).card)
  have he : Tracks P E := (forced_tracks P).sub hf
  obtain ⟨hi,_,hb⟩ := repair_ok hr he _ (le_refl _)
  have hv : defects P E ⊆ E := filter_subset _ _
  have hv' : forced P ⊆ covers P := filter_subset _ _
  have h1 : E.card ≤ F.card + (covers P \ T).card := by
    refine (hb T ht hc).trans (Nat.add_le_add_left (card_le_card ?_) _)
    exact fun _ hg => mem_sdiff.mpr ⟨hv' (hf (hv (mem_sdiff.mp hg).1)),(mem_sdiff.mp hg).2⟩
  have h2 : (forced P).card ≤ E.card + 2*(covers P \ T).card := by
    refine (hsb T hs).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_card ?_)) _)
    exact fun _ hg => mem_sdiff.mpr ⟨hv' (mem_sdiff.mp hg).1,(mem_sdiff.mp hg).2⟩
  have h3 := forced_loss ht hr
  have h4 := cross_bound ht hr hs
  have h5 : (chart P).card ≤ (sinks P F).card := card_image_le
  have h6 : (sinks P F).card = P.taxa.card - F.card := (he.sub hi).count_sinks
  have h7 := ht.count_sinks
  omega

theorem chart_size (hr : Reduced P) (hn : 2 ≤ P.taxa.card) (hf : Feasible m P k) :
    (chart P).card ≤ chartBound k := by
  obtain ⟨G,hg,hk,hd⟩ := hf
  obtain ⟨p,h⟩ := from_witness hg hr hn hd
  have hsize := h.shortfall.trans (Nat.mul_le_mul_left _ hk)
  have hs := Nat.pow_le_pow_left hsize 2
  exact (chart_estimate hr h.tracks h.sparse h.clean).trans
    (Nat.add_le_add hsize (Nat.mul_le_mul_left 5 hs))

end TemporalRefinement
