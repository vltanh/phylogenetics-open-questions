module

public import CoverTransfer.Defs

@[expose] public section

namespace CoverTransfer

theorem recover_covers {V : Type} [DecidableEq V] (edges : Finset (V × V)) (selected : Finset V) :
    Covers edges (recover edges selected) := by
  intro e he
  by_cases h₁ : e.1 ∈ selected
  · exact Or.inl (Finset.mem_union_left _ h₁)
  by_cases h₂ : e.2 ∈ selected
  · exact Or.inr (Finset.mem_union_left _ h₂)
  exact Or.inl (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he, h₁, h₂⟩)))

theorem recover_card_bound {V : Type} [DecidableEq V] (edges : Finset (V × V)) (selected : Finset V) :
    (recover edges selected).card ≤ selected.card + (missed edges selected).card := by
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _)

theorem recover_budget {V : Type} [DecidableEq V] (edges : Finset (V × V)) (selected : Finset V) (score : ℕ)
    (charge : 2 * selected.card + 2 * (missed edges selected).card ≤ score) :
    Covers edges (recover edges selected) ∧ 2 * (recover edges selected).card ≤ score := by
  exact ⟨recover_covers edges selected, by
    have h := recover_card_bound edges selected
    omega⟩

/-- The construction charges two changes for each selected vertex and each missed edge.
A minimum cover supplies a switching with cost at most twice its cardinality. -/
theorem exact_optimum_from_charges {V : Type} [DecidableEq V] (edges : Finset (V × V)) (selected bestCover : Finset V)
    (score : ℕ) (minimum : ∀ cover, Covers edges cover → bestCover.card ≤ cover.card)
    (charge : 2 * selected.card + 2 * (missed edges selected).card ≤ score)
    (upper : score ≤ 2 * bestCover.card) :
    score = 2 * bestCover.card := by
  have ⟨hc, hb⟩ := recover_budget edges selected score charge
  have hm := minimum _ hc
  omega

theorem fixed_factor_transfers {V : Type} [DecidableEq V] (edges : Finset (V × V)) (selected : Finset V) (score tau : ℕ)
    (factor : ℝ) (charge : 2 * selected.card + 2 * (missed edges selected).card ≤ score)
    (approx : (score : ℝ) ≤ factor * (2 * (tau : ℝ))) :
    Covers edges (recover edges selected) ∧ ((recover edges selected).card : ℝ) ≤ factor * tau := by
  have ⟨hc, hb⟩ := recover_budget edges selected score charge
  have hbr : 2 * ((recover edges selected).card : ℝ) ≤ score := by exact_mod_cast hb
  constructor
  · exact hc
  · linarith


/-- A fixed factor below two leaves a strict gap for sufficiently large fixed parameter. -/
theorem gap_parameter (factor : ℝ) (h : factor < 2) :
    ∃ m : ℕ, 4 ≤ m ∧ factor * ((m : ℝ) / 2 + 1) < (m : ℝ) - 1 := by
  have hpos : 0 < 2 - factor := sub_pos.mpr h
  obtain ⟨m, hm⟩ := exists_nat_gt (max 4 (6 / (2 - factor)))
  have h4 : (4 : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hratio : 6 / (2 - factor) < (m : ℝ) := (le_max_right _ _).trans_lt hm
  have hmul := (div_lt_iff₀ hpos).mp hratio
  have hnat : (4 : ℕ) < m := by exact_mod_cast h4
  exact ⟨m, hnat.le, by nlinarith⟩

end CoverTransfer
