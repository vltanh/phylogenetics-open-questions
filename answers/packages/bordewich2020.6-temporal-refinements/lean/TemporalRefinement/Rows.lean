module

public import TemporalRefinement.Defs

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}


theorem prune_mem :
    D ∈ prune X x t ↔ (∃ C ∈ t, C.erase x = D) ∧ 2 ≤ D.card ∧ D ≠ X.erase x := by
  simp only [prune, mem_filter, mem_image]

theorem restrict_mem : u ∈ (restrict P x).rows ↔
    ∃ t ∈ P.rows, prune P.taxa x t = u := by
  exact mem_image

@[simp] theorem restrict_taxa : (restrict P x).taxa = P.taxa.erase x := rfl

theorem prune_laminar {C E : Finset ℕ} (hc : Laminar C E) :
    Laminar (C.erase x) (E.erase x) := by
  rcases hc with he | he | he
  · exact Or.inl (he.mono (erase_subset _ _) (erase_subset _ _))
  · exact Or.inr (Or.inl (erase_subset_erase _ he))
  · exact Or.inr (Or.inr (erase_subset_erase _ he))

theorem prune_ok (h : RowOk X t) : RowOk (X.erase x) (prune X x t) := by
  constructor
  · intro D hD
    obtain ⟨⟨C,hC,rfl⟩,hr⟩ := prune_mem.mp hD
    exact ⟨erase_subset_erase _ (h.1 _ hC).1,hr⟩
  · intro D hD E hE
    obtain ⟨⟨C,hC,rfl⟩,_⟩ := prune_mem.mp hD
    obtain ⟨⟨B,hB,rfl⟩,_⟩ := prune_mem.mp hE
    exact prune_laminar (h.2 C hC B hB)

theorem restrict_good (h : good P) (hn : (P.taxa.erase x).Nonempty) :
    good (restrict P x) := by
  refine ⟨hn,h.2.1.image _,?_⟩
  intro t ht
  obtain ⟨u,hu,rfl⟩ := restrict_mem.mp ht
  exact prune_ok (h.2.2 u hu)

theorem Move.good (h : Move m P x D) (hp : good P) : good (restrict P x) :=
  restrict_good hp (h.donors.mono h.inside)

theorem Move.many (h : Move m P x D) : 2 ≤ P.taxa.card := by
  have hc := card_pos.mpr (h.donors.mono h.inside)
  rw [card_erase_of_mem h.live] at hc
  omega

theorem sib.refl (t : Row) (x : ℕ) : sib t x x := fun _ _ => Iff.rfl

theorem sib.symm (h : sib t x y) : sib t y x := fun C hc => (h C hc).symm

theorem sib.trans (h : sib t x y) (u : sib t y z) : sib t x z :=
  fun C hc => (h C hc).trans (u C hc)

theorem sib.prune (h : sib t x y) (hx : x ≠ z) (hy : y ≠ z) :
    sib (prune X z t) x y := by
  intro D hD
  obtain ⟨⟨C,hC,rfl⟩,_⟩ := prune_mem.mp hD
  rw [mem_erase, mem_erase, and_iff_right hx, and_iff_right hy, h C hC]

theorem prune_comm (X : Finset ℕ) (t : Row) (x y : ℕ) :
    prune (X.erase x) y (prune X x t) = prune (X.erase y) x (prune X y t) := by
  have aux (a b : ℕ) :
      prune (X.erase a) b (prune X a t) ⊆ prune (X.erase b) a (prune X b t) := by
    intro D hD
    obtain ⟨⟨E,hE,rfl⟩,hs,hn⟩ := prune_mem.mp hD
    obtain ⟨⟨C,hC,rfl⟩,_⟩ := prune_mem.mp hE
    rw [erase_right_comm] at hs hn ⊢
    rw [show (X.erase a).erase b = _ from erase_right_comm] at hn
    refine prune_mem.mpr ⟨⟨_,prune_mem.mpr ⟨⟨C,hC,rfl⟩,?_,?_⟩,rfl⟩,hs,hn⟩
    · exact hs.trans (card_le_card (erase_subset _ _))
    · intro he
      exact hn (congrArg (fun R : Finset ℕ => R.erase a) he)
  exact Subset.antisymm (aux _ _) (aux _ _)

theorem restrict_comm (P : Profile) (x y : ℕ) :
    restrict (restrict P x) y = restrict (restrict P y) x := by
  have formula (a b : ℕ) : restrict (restrict P a) b =
      ⟨(P.taxa.erase a).erase b, P.rows.image
        (fun u => prune (P.taxa.erase a) b (prune P.taxa a u))⟩ := by
    simp only [restrict, prune, image_image, Function.comp_def]
    rfl
  rw [formula, formula y, erase_right_comm]
  congr 1
  exact image_congr fun _ _ => prune_comm _ _ x y

theorem Plays.weaken (h : Plays m P j) (hle : j ≤ k) : Plays m P k := by
  cases h with
  | done hh => exact .done hh
  | pick h t hj => exact .pick h t (hj.trans hle)

theorem mem_mates : y ∈ mates P x ↔
    (y ≠ x ∧ y ∈ P.taxa) ∧ ∃ t ∈ P.rows, sib t x y := by
  simp only [mates, mem_filter, mem_erase]

theorem Shared.move (h : Shared P x y) (m : Bool) : Move m P x {y} :=
  ⟨h.1,singleton_subset_iff.mpr (mem_erase.mpr ⟨h.2.2.1.symm,h.2.1⟩),
    singleton_nonempty _,by simp,fun t ht => ⟨y,mem_singleton_self _,h.2.2.2 t ht⟩⟩

end TemporalRefinement
