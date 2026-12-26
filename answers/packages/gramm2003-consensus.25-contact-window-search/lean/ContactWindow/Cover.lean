module

public import ContactWindow.Defs

@[expose] public section

open Finset

namespace ContactWindow

private theorem retained_iff_compl_cover {r : ℕ} (f : Slot r → ContactMatch)
    (X : Finset (Slot r)) : Retained f X ↔ SlotCover f Xᶜ := by
  classical
  constructor
  · intro h u v hc
    by_contra hn
    push Not at hn
    obtain ⟨hu, hv⟩ := hn
    have hu' : u ∈ X := by simpa using hu
    have hv' : v ∈ X := by simpa using hv
    obtain ⟨hd, ha⟩ := h u hu' v hv' hc.1
    exact hc.2.elim hd (fun hna => hna ha)
  · intro h u hu v hv hne
    have hnc : ¬ Conflict f u v := by
      intro hc
      exact (h u v hc).elim (fun hcu => (mem_compl.mp hcu) hu)
        (fun hcv => (mem_compl.mp hcv) hv)
    refine ⟨fun he => hnc ⟨hne, Or.inl he⟩, ?_⟩
    by_contra hco
    exact hnc ⟨hne, Or.inr hco⟩

theorem retained_iff_cover {r : ℕ} (f : Slot r → ContactMatch) (h : ℕ) :
    (∃ X : Finset (Slot r), Retained f X ∧ r - h ≤ X.card) ↔
      ∃ Y : Finset (Slot r), SlotCover f Y ∧ Y.card ≤ r + h := by
  classical
  have hcard (X : Finset (Slot r)) : Xᶜ.card = r * 2 - X.card := by
    simp [card_compl, Slot]
  have hlimit (X : Finset (Slot r)) : X.card ≤ r * 2 := by
    simpa [Slot] using X.card_le_univ
  constructor
  · rintro ⟨X, hX, hn⟩
    refine ⟨Xᶜ, (retained_iff_compl_cover f X).mp hX, ?_⟩
    rw [hcard]
    omega
  · rintro ⟨Y, hY, hn⟩
    refine ⟨Yᶜ, (retained_iff_compl_cover f Yᶜ).mpr (by simpa using hY), ?_⟩
    have hb := hlimit Y
    rw [hcard]
    omega

theorem slot_lp_value {r : ℕ} (f : Slot r → ContactMatch) :
    (∃ x : Slot r → ℚ, FractionalCover f x ∧ (∑ u, x u) = (r : ℚ)) ∧
      ∀ x : Slot r → ℚ, FractionalCover f x → (r : ℚ) ≤ ∑ u, x u := by
  constructor
  · refine ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, fun _ _ _ => by norm_num⟩, ?_⟩
    simp [Slot]
  · intro x hx
    have h (i : Fin r) : (1 : ℚ) ≤ x (i, false) + x (i, true) :=
      hx.2 _ _ ⟨by simp, Or.inl rfl⟩
    simpa [Slot, Fintype.sum_prod_type, Fintype.sum_bool, add_comm] using
      (sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin r))) => h i))

end ContactWindow
