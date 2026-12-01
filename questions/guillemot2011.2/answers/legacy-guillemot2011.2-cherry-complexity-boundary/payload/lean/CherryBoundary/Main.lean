module

public import CherryBoundary.Reconstruct

@[expose] public section

namespace CherryBoundary

open BTree

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Exact unrestricted budget equivalence for the original common-anchor triplet reduction. -/
theorem common_anchor_iff {α : Type} [Fintype α] [DecidableEq α] (E : α → α → Prop) (hl : ∀ u, ¬ E u u) (k : ℕ) :
    TreeBudget E k ↔ Colorable E (k + 1) := by
  constructor
  · rintro ⟨t, hc, hd, hk⟩
    obtain ⟨c, hcard⟩ := common_anchor_lower E hl t hc hd
    exact ⟨c, by omega⟩
  · rintro ⟨c, hcard⟩
    obtain ⟨t, hc, hd, _, hdup, _⟩ := common_anchor_upper c
    exact ⟨t, hc, hd, by omega⟩

/-- Every solution has a solution of no greater cost that repeats only the anchor. -/
theorem anchor_normal_form {α : Type} [Fintype α] [DecidableEq α] (E : α → α → Prop) (hl : ∀ u, ¬ E u u)
    (t : BTree (Option α)) (hc : t.Covers) (hd : AnchorConsistent E t) :
    ∃ t' : BTree (Option α), t'.Covers ∧ AnchorConsistent E t' ∧
      (∀ u : α, t'.mult (some u) = 1) ∧
      t'.duplications ≤ t.duplications ∧ t'.cherries ≤ t.duplications + 1 := by
  obtain ⟨c, hcard⟩ := common_anchor_lower E hl t hc hd
  obtain ⟨t', hc', hd', hu, hdup, hch⟩ := common_anchor_upper c
  exact ⟨t', hc', hd', hu, by omega, by omega⟩

theorem cherry_budget_iff (E : α → α → Prop) (hl : ∀ u, ¬ E u u) (k : ℕ) :
    CherryBudget E k (k + 1) ↔ TreeBudget E k := by
  constructor
  · rintro ⟨t, hc, hd, hk, _⟩
    exact ⟨t, hc, hd, hk⟩
  · rintro ⟨t, hc, hd, hk⟩
    obtain ⟨t', hc', hd', _, hk', hch⟩ := anchor_normal_form E hl t hc hd
    exact ⟨t', hc', hd', by omega, by omega⟩

/-- Acyclic two-colorability is equivalent to one-duplication feasibility even with at most
two actual cherries. In particular, no nonanchor label is protected in this statement. -/
theorem two_cherry_iff {α : Type} [Fintype α] [DecidableEq α] (E : α → α → Prop) (hl : ∀ u, ¬ E u u) :
    CherryBudget E 1 2 ↔ Colorable E 2 := by
  calc
    CherryBudget E 1 2 ↔ TreeBudget E 1 := cherry_budget_iff E hl 1
    _ ↔ Colorable E 2 := common_anchor_iff E hl 1

theorem cherry_cap_iff (E : α → α → Prop) (hl : ∀ u, ¬ E u u)
    (k c : ℕ) (hcap : k + 1 ≤ c) :
    CherryBudget E k c ↔ Colorable E (k + 1) := by
  constructor
  · rintro ⟨t, hc, hd, hk, _⟩
    exact (common_anchor_iff E hl k).mp ⟨t, hc, hd, hk⟩
  · intro h
    have hb := (common_anchor_iff E hl k).mpr h
    obtain ⟨t, hc, hd, hk, hch⟩ := (cherry_budget_iff E hl k).mpr hb
    exact ⟨t, hc, hd, hk, hch.trans hcap⟩

/-- Tree-to-color extraction does not worsen a multiplicative approximation factor. -/
theorem approximation_palette_bound {α : Type} [Fintype α] [DecidableEq α]
    (E : α → α → Prop) (hl : ∀ u, ¬ E u u)
    (t : BTree (Option α)) (hc : t.Covers) (hd : AnchorConsistent E t)
    (q : ℕ) (rho : ℝ) (hrho : 1 ≤ rho)
    (hcost : (t.duplications : ℝ) ≤ rho * ((q : ℝ) - 1)) :
    ∃ c : OrderedColoring E, (Fintype.card c.Color : ℝ) ≤ rho * (q : ℝ) := by
  obtain ⟨c, hcard⟩ := common_anchor_lower E hl t hc hd
  have hreal : (Fintype.card c.Color : ℝ) ≤ (t.duplications : ℝ) + 1 := by
    exact_mod_cast hcard
  exact ⟨c, by nlinarith⟩

noncomputable def distinctColoring (E : α → α → Prop) (hl : ∀ u, ¬ E u u) :
    OrderedColoring E where
  Color := Option α
  finiteColor := inferInstance
  nonemptyColor := inferInstance
  assign := some
  height := fun _ => 0
  decreases := by
    intro u v he hs
    have huv := Option.some_injective α hs
    subst v
    exact False.elim (hl u he)

theorem colorable_pos {E : α → α → Prop} {q : ℕ} (h : Colorable E q) : 0 < q := by
  obtain ⟨c, hc⟩ := h
  have hp := Fintype.card_pos (α := c.Color)
  omega

theorem minimum_transfer (E : α → α → Prop) (hl : ∀ u, ¬ E u u)
    {q : ℕ} (hq : IsLeast {r : ℕ | Colorable E r} q) :
    IsLeast {k : ℕ | TreeBudget E k} (q - 1) := by
  have hpos := colorable_pos hq.1
  constructor
  · apply (common_anchor_iff E hl (q - 1)).mpr
    simpa only [Nat.sub_add_cancel (Nat.succ_le_iff.mpr hpos)] using hq.1
  · intro k hk
    have hcolor := (common_anchor_iff E hl k).mp hk
    have hle : q ≤ k + 1 := hq.2 hcolor
    omega

/-- Both minima exist, and the minimum duplication count is one less than the minimum
positive acyclic palette size. This includes the empty-digraph convention explicitly. -/
theorem minimum_values {α : Type} [Fintype α] [DecidableEq α] (E : α → α → Prop) (hl : ∀ u, ¬ E u u) :
    ∃ q : ℕ, 0 < q ∧ IsLeast {r : ℕ | Colorable E r} q ∧
      IsLeast {k : ℕ | TreeBudget E k} (q - 1) := by
  classical
  have hex : ∃ q : ℕ, Colorable E q :=
    ⟨Fintype.card (distinctColoring E hl).Color, distinctColoring E hl, le_rfl⟩
  let q := Nat.find hex
  have hc : Colorable E q := Nat.find_spec hex
  have hq : IsLeast {r : ℕ | Colorable E r} q :=
    ⟨hc, fun _ hr => Nat.find_min' hex hr⟩
  exact ⟨q, colorable_pos hc, hq, minimum_transfer E hl hq⟩

end CherryBoundary
