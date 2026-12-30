module

public import TemporalRefinement.Construction
public import TemporalRefinement.Markers

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}


theorem small_row (h : RowOk X t) (hn : X.card ≤ 2) : t = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro C hc
  obtain ⟨hsub,h2,hne⟩ := h.1 C hc
  exact hne (eq_of_subset_of_card_le hsub (hn.trans h2))

theorem pair_sib (h : RowOk X t) (hn : 2 ≤ X.card) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ sib t x y := by
  obtain ⟨B,hb,hmin⟩ := exists_min_image (insert X t) Finset.card (insert_nonempty _ _)
  have hsz : 2 ≤ B.card := by
    rcases mem_insert.mp hb with he | he
    · exact he.symm ▸ hn
    exact (h.1 B he).2.1
  obtain ⟨z,hz,w,hw,hne⟩ := one_lt_card.mp hsz
  have hi := inside_top h hb
  refine ⟨z,hi hz,w,hi hw,hne,?_⟩
  intro C hc
  have hc' : C ∈ insert X t := mem_insert_of_mem hc
  rcases laminar_top h hb hc' with hd | hd | hd
  · exact iff_of_false (disjoint_left.mp hd hz) (disjoint_left.mp hd hw)
  · exact iff_of_true (hd hz) (hd hw)
  rw [eq_of_subset_of_card_le hd (hmin C hc')]
  exact iff_of_true hz hw

theorem erase_into (h : RowOk X t) (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y)
    (hs : sib t x y) (hc : C ∈ t) :
    C.erase x ∈ insert ({y} : Finset ℕ) (prune X x t) := by
  obtain ⟨_,hsize,hnot⟩ := h.1 _ hc
  have hd : C.erase x ≠ X.erase x := fun he => hnot
    (erase_same hne.symm he (hs C hc) (iff_of_true hx hy))
  by_cases he : 2 ≤ (C.erase x).card
  · exact mem_insert_of_mem (prune_mem.mpr ⟨⟨_,hc,rfl⟩,he,hd⟩)
  have hcx : x ∈ C := by
    by_contra hh
    rw [erase_eq_of_notMem hh] at he
    exact he hsize
  have hcy : y ∈ C.erase x := mem_erase.mpr ⟨hne.symm,(hs C hc).mp hcx⟩
  exact mem_insert.mpr (Or.inl (eq_of_subset_of_card_le (singleton_subset_iff.mpr hcy)
    (by rw [card_singleton];omega)).symm)

theorem row_bound (h : RowOk X t) : t.card ≤ X.card - 2 := by
  induction hn : X.card using Nat.strong_induction_on generalizing X t with
  | ind n ih =>
    by_cases hs : X.card ≤ 2
    · rw [small_row h hs,card_empty]
      exact Nat.zero_le _
    obtain ⟨x,hx,y,hy,hne,hxy⟩ := pair_sib h (by omega)
    have hh : t.card ≤ (insert {y} (prune X x t)).card := by
      apply card_le_card_of_injOn (fun C => C.erase x)
      · exact fun _ hc => erase_into h hx hy hne hxy hc
      intro C hc D hd he
      exact erase_same hne.symm he (hxy _ hc) (hxy _ hd)
    have hlt : (X.erase x).card < n := by rw [card_erase_of_mem hx];omega
    have hm := ih _ hlt (prune_ok h) rfl
    rw [card_erase_of_mem hx] at hm
    have := card_insert_le ({y} : Finset ℕ) (prune X x t)
    omega

theorem one_row_plays (h : RowOk X t) (hn : X.Nonempty) (m : Bool) :
    Plays m ⟨X,{t}⟩ 0 := by
  induction hc : X.card using Nat.strong_induction_on generalizing X t with
  | ind n ih =>
    have hh := card_pos.mpr hn
    by_cases he : X.card = 1
    · exact .done he
    obtain ⟨x,hx,y,hy,hne,hxy⟩ := pair_sib h (by omega)
    have hs : Shared ⟨X,{t}⟩ x y := by
      refine ⟨hx,hy,hne,?_⟩
      intro u hu
      rw [show u = t from mem_singleton.mp hu]
      exact hxy
    refine .pick (hs.move m) (j := 0) ?_ (by simp)
    have hr : restrict ⟨X,{t}⟩ x = ⟨X.erase x,{prune X x t}⟩ := by
      simp only [restrict,prune,image_singleton]
    rw [hr]
    have hlt : (X.erase x).card < n := by rw [card_erase_of_mem hx];omega
    exact ih _ hlt (prune_ok h) ⟨_,mem_erase.mpr ⟨hne.symm,hy⟩⟩ rfl

end TemporalRefinement
