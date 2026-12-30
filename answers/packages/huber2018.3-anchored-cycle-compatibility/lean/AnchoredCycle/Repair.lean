module

public import AnchoredCycle.Ranks
public import Mathlib.Algebra.Order.Field.Basic
public import AnchoredCycle.Private

@[expose] public section

namespace AnchoredCycle.Sparse

open Finset

theorem set_first {a b : ℚ} (hne : a ≠ b) (C : Finset ℚ) :
    ∃ r ∉ C, middle r a b := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨r,hr,hc⟩ := (Set.Iio_infinite a).exists_notMem_finset C
    exact ⟨r,hc,.inl ⟨hr,h⟩⟩
  · obtain ⟨r,hr,hc⟩ := (Set.Ioi_infinite a).exists_notMem_finset C
    exact ⟨r,hc,.inr ⟨h,hr⟩⟩

theorem set_middle {a b : ℚ} (hne : a ≠ b) (C : Finset ℚ) :
    ∃ r ∉ C, middle a r b := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨r,hr,hc⟩ := (Set.Ioo_infinite h).exists_notMem_finset C
    exact ⟨r,hc,.inl hr⟩
  · obtain ⟨r,hr,hc⟩ := (Set.Ioo_infinite h).exists_notMem_finset C
    exact ⟨r,hc,.inr hr⟩

variable {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ}
  {s : Color → α → α} {F : Finset α} {f : α → ℚ}

theorem one_block (hs : Safe (2*d) s) (hd : 1 ≤ d)
    (hf : Function.Injective f) {a x : α} (hx : x ∈ block s a) :
    ∃ r ∉ univ.image f, Fits s {a} (Function.update f x r) := by
  have hj := distinct_colors hs hd a
  have h01 : s 0 a ≠ s 1 a := hj.ne (by decide)
  have h02 : s 0 a ≠ s 2 a := hj.ne (by decide)
  have h12 : s 1 a ≠ s 2 a := hj.ne (by decide)
  obtain ⟨i,rfl⟩ := mem_block.mp hx
  fin_cases i
  · obtain ⟨r,hr,h⟩ := set_first (hf.ne h12) (univ.image f)
    exact ⟨r,hr, by simpa [Fits, h01.symm, h02.symm] using h⟩
  · obtain ⟨r,hr,h⟩ := set_middle (hf.ne h02) (univ.image f)
    exact ⟨r,hr, by simpa [Fits, h01, h12.symm] using h⟩
  · obtain ⟨r,hr,h⟩ := set_first (hf.ne h01.symm) (univ.image f)
    refine ⟨r,hr, ?_⟩
    simpa [Fits, h02, h12, middle, or_comm] using h

/-- `lem:repair` Moving a private label realizes an extra row. -/
theorem repair (hs : Safe (2*d) s) (hc : F.card ≤ d) {a x : α}
    (ha : a ∈ F) (hx : x ∈ block s a) (hp : x ∉ taxa s (F.erase a))
    (hf : Function.Injective f) (h : Fits s (F.erase a) f) :
    ∃ g : α → ℚ, Function.Injective g ∧ Fits s F g ∧ ∀ y, y ≠ x → g y = f y := by
  have hpos := card_pos.mpr (show F.Nonempty from ⟨a,ha⟩)
  obtain ⟨r,hr,hm⟩ := one_block hs (by omega) hf hx
  refine ⟨Function.update f x r, update_injective hf x hr, ?_,
    fun _ he => Function.update_of_ne he _ _⟩
  intro b hb
  by_cases he : b = a
  · exact hm b (by simp [he])
  · have hb' := mem_erase.mpr ⟨he,hb⟩
    have hn (i : Color) : s i b ≠ x :=
      fun h' => hp (mem_taxa.mpr ⟨b,hb',mem_block.mpr ⟨i,h'⟩⟩)
    simpa [hn] using h b hb'

/-- `lem:repair` Repair preserves the order of protected labels. -/
theorem protect (hs : Safe (2*d) s) (hc : F.card ≤ d) (Q : Finset α)
    (P : (α → ℚ) → Prop) (stable : ∀ f g, P f → (∀ x ∈ Q, g x = f x) → P g)
    (small : ∀ S ⊆ F, privateTaxa s S ⊆ Q →
      ∃ f : α → ℚ, Function.Injective f ∧ Fits s S f ∧ P f) :
    ∃ f : α → ℚ, Function.Injective f ∧ Fits s F f ∧ P f := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases h : privateTaxa s F ⊆ Q
    · exact small F Subset.rfl h
    obtain ⟨x,hx,hq⟩ := not_subset.mp h
    obtain ⟨a,ha,hx,hp⟩ := private_iff.mp hx
    have hsub : F.erase a ⊆ F := erase_subset _ _
    obtain ⟨f,hf,hm,hf'⟩ := ih _ (erase_ssubset ha) (card_erase_le.trans hc)
      (fun S hS => small S (hS.trans hsub))
    obtain ⟨g,hg,hg',ha'⟩ := repair hs hc ha hx hp hf hm
    refine ⟨g,hg,hg',stable f g hf' ?_⟩
    exact fun y hy => ha' y (fun he => hq (he ▸ hy))

/-- `lem:repair` Every small subfamily has a rational realization. -/
theorem local_fit (hs : Safe (2*d) s) (hc : F.card ≤ d) :
    ∃ f : α → ℚ, Function.Injective f ∧ Fits s F f := by
  have h := protect hs hc ∅ (fun _ => True) (by simp)
  suffices ∀ S ⊆ F, privateTaxa s S ⊆ ∅ →
      ∃ f : α → ℚ, Function.Injective f ∧ Fits s S f ∧ True by
    simpa using h this
  intro S hS he
  have h : S = ∅ := by
    by_contra! hn
    have hl := private_lower hs hn ((card_le_card hS).trans hc)
    have hm := card_le_card he
    simp at hm
    simp [hm] at hl
  obtain ⟨f,hf,_⟩ := outside (α := α)
  exact ⟨f,hf,by simp [Fits,h]⟩

end AnchoredCycle.Sparse
