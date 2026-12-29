module
public import PhaseObstructions.Extension
public import Mathlib.Data.Finset.Powerset
@[expose] public noncomputable section
namespace PhaseObstructions
open Finset
open scoped Classical
variable {R : Type} {m : ℕ} {A : Matrix R m} {U V : Finset R} {P Q : Phase R m} {r : R} {i j : Fin m} {rooted : Bool}

theorem minimal_exists (hn : ¬fits rooted A U) :
    ∃ W ⊆ U, minimalBad rooted A W := by
  let choices := U.powerset.filter fun W => ¬fits rooted A W
  have hu : U ∈ choices := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hn⟩
  obtain ⟨W,hw,hm⟩ := exists_min_image choices card ⟨U,hu⟩
  obtain ⟨hs,hb⟩ := mem_filter.mp hw
  have hwu := mem_powerset.mp hs
  refine ⟨W,hwu,hb,?_⟩
  intro V hv
  by_contra h
  have hvc : V ∈ choices := mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.trans (ssubset_def.mp hv).1 hwu),h⟩
  exact Nat.not_lt_of_ge (hm _ hvc) (card_lt_card hv)

theorem minimal_bound {R : Type} {m h : ℕ} (rooted : Bool) (A : Matrix R m)
    (U W : Finset R) (c : R → R) (hs : separated A U c) (hb : bounded A U c h)
    (hw : W ⊆ U) (bad : minimalBad rooted A W) : W.card ≤ max 4 (3*h) := by
  have hs' : separated A W c := fun r hr s h' => hs r (hw hr) s (hw h')
  have hb' : bounded A W c h := by
    intro a
    have sub : bucket A W c a ⊆ bucket A U c a := by
      intro r hr
      exact mem_filter.mpr ⟨hw (mem_filter.mp hr).1,(mem_filter.mp hr).2⟩
    exact (card_le_card (image_mono _ sub)).trans (hb a)
  by_contra! hn
  apply bad.1
  apply (overlap_criterion rooted A W c hs' hb').mpr
  intro V hv hk
  exact bad.2 V (ssubset_def.mpr ⟨hv,fun h => (Nat.not_le.mpr hn) ((card_le_card h).trans hk)⟩)

theorem row_budget {R : Type} [DecidableEq R] {m : ℕ} (rooted : Bool)
    (A : Matrix R m) (U : Finset R) (k : ℕ) :
    rowSearch rooted A k U ↔ ∃ D : Finset R, D.card ≤ k ∧ fits rooted A (U \ D) := by
  induction k generalizing U with
  | zero => simp [rowSearch]
  | succ k ih =>
    rw [rowSearch]
    by_cases hf : fits rooted A U
    · exact iff_of_true (.inl hf) ⟨∅,by simp,by simpa⟩
    rw [or_iff_right hf]
    constructor
    · intro g
      obtain ⟨W,hs,hb⟩ := minimal_exists hf
      obtain ⟨r,_,hr⟩ := g W hs hb
      obtain ⟨D,hd,h⟩ := (ih _).mp hr
      refine ⟨insert r D,(card_insert_le _ _).trans (Nat.succ_le_succ hd),restriction h ?_⟩
      intro x hx
      simpa [mem_sdiff,mem_erase,not_or,and_assoc,and_left_comm,and_comm] using hx
    · rintro ⟨D,hd,h⟩ W hs hb
      have no : ¬ W ⊆ U \ D := fun t => hb.1 (restriction h t)
      obtain ⟨r,hr,ht⟩ := not_subset.mp no
      have hrd : r ∈ D := by simpa [hs hr] using ht
      refine ⟨r,hr,(ih _).mpr ⟨D.erase r,by rw [card_erase_of_mem hrd]; omega,restriction h ?_⟩⟩
      intro x hx
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨(mem_erase.mp h1).2,
        fun h3 => h2 (mem_erase.mpr ⟨(mem_erase.mp h1).1,h3⟩)⟩

end PhaseObstructions
