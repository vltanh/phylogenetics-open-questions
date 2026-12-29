module

public import ColumnNormalization.TreeColumns

@[expose] public noncomputable section
open scoped BigOperators Classical

namespace ColumnNormalization

variable {α : Type*}

theorem unit_product_bounds (a b : ℝ) (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1) :
    0 < a * b ∧ a * b ≤ 1 := by
  refine ⟨mul_pos ha.1 hb.1, ?_⟩
  calc
    a * b ≤ a * 1 := mul_le_mul_of_nonneg_left hb.2 ha.1.le
    _ ≤ 1 := by simpa only [mul_one] using ha.2

theorem unit_product_eq_one (a b : ℝ) (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1) :
    a * b = 1 ↔ a = 1 ∧ b = 1 := by
  constructor
  · intro h
    have hab : a * b ≤ a := by simpa using mul_le_mul_of_nonneg_left hb.2 ha.1.le
    have hba : a * b ≤ b := by simpa using mul_le_mul_of_nonneg_right ha.2 hb.1.le
    exact ⟨le_antisymm ha.2 (by linarith), le_antisymm hb.2 (by linarith)⟩
  · rintro ⟨rfl, rfl⟩; norm_num

theorem ancestral_mass_bounds [Fintype α] (t : InsertionTree α) (ht : TreeValid t) :
    0 < ancestralMass t ∧ ancestralMass t ≤ 1 := by
  induction t with
  | leaf => exact ⟨by norm_num [ancestralMass], le_rfl⟩
  | fork e f l r ihl ihr =>
      obtain ⟨he, hf, hl, hr⟩ := ht
      exact unit_product_bounds _ _
        (unit_product_bounds _ _ ⟨sub_pos.mpr he.1.2, by linarith [he.1.1]⟩ (ihl hl))
        (unit_product_bounds _ _ ⟨sub_pos.mpr hf.1.2, by linarith [hf.1.1]⟩ (ihr hr))

theorem ancestral_mass_one_iff [Fintype α] (t : InsertionTree α) (ht : TreeValid t) :
    ancestralMass t = 1 ↔ inactiveTree t := by
  induction t with
  | leaf => simp [ancestralMass, inactiveTree]
  | fork e f l r ihl ihr =>
      obtain ⟨he, hf, hl, hr⟩ := ht
      have hel : 0 < 1 - e.xi ∧ 1 - e.xi ≤ 1 :=
        ⟨sub_pos.mpr he.1.2, by linarith [he.1.1]⟩
      have hfr : 0 < 1 - f.xi ∧ 1 - f.xi ≤ 1 :=
        ⟨sub_pos.mpr hf.1.2, by linarith [hf.1.1]⟩
      have hdl := ancestral_mass_bounds l hl
      have hdr := ancestral_mass_bounds r hr
      rw [ancestralMass, unit_product_eq_one _ _
        (unit_product_bounds _ _ hel hdl) (unit_product_bounds _ _ hfr hdr),
        unit_product_eq_one _ _ hel hdl, unit_product_eq_one _ _ hfr hdr,
        ihl hl, ihr hr]
      simp only [inactiveTree, sub_eq_self]

theorem branch_mass_one_iff [Fintype α] (e : InsertionBranch α) (he : BranchValid e)
    (t : InsertionTree α) (ht : TreeValid t) :
    (1 - e.xi) * ancestralMass t = 1 ↔ e.xi = 0 ∧ inactiveTree t := by
  rw [unit_product_eq_one _ _
    ⟨sub_pos.mpr he.1.2, by linarith [he.1.1]⟩ (ancestral_mass_bounds t ht),
    ancestral_mass_one_iff t ht]
  simp only [sub_eq_self]

/-- Additive defect at every fork, without a sign or validity hypothesis. -/
theorem defect_identity (t : InsertionTree α) :
    ancestralMass t + insertionMass t - 1 = totalDefect t := by
  induction t with
  | leaf => norm_num [ancestralMass, insertionMass, totalDefect]
  | fork e f l r ihl ihr =>
      simp only [ancestralMass, insertionMass, totalDefect]
      rw [← ihl, ← ihr]
      ring

theorem defect_nonneg [Fintype α] (t : InsertionTree α) (ht : TreeValid t) :
    0 ≤ totalDefect t := by
  induction t with
  | leaf => exact le_rfl
  | fork e f l r ihl ihr =>
      obtain ⟨he, hf, hl, hr⟩ := ht
      have ha := unit_product_bounds _ _
        ⟨sub_pos.mpr he.1.2, by linarith [he.1.1]⟩ (ancestral_mass_bounds l hl)
      have hb := unit_product_bounds _ _
        ⟨sub_pos.mpr hf.1.2, by linarith [hf.1.1]⟩ (ancestral_mass_bounds r hr)
      exact add_nonneg (add_nonneg (ihl hl) (ihr hr))
        (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2))

theorem inactive_masses (t : InsertionTree α) (ht : inactiveTree t) :
    ancestralMass t = 1 ∧ insertionMass t = 0 ∧ totalDefect t = 0 := by
  induction t with
  | leaf => simp [ancestralMass, insertionMass, totalDefect]
  | fork e f l r ihl ihr =>
      obtain ⟨⟨he, hl⟩, ⟨hf, hr⟩⟩ := ht
      obtain ⟨hdl, hfl, hδl⟩ := ihl hl
      obtain ⟨hdr, hfr, hδr⟩ := ihr hr
      simp [ancestralMass, insertionMass, totalDefect, he, hf, hdl, hdr, hfl, hfr, hδl, hδr]

/-- Sharp structural condition: positive insertion parameters may occur along one lineage only. -/
theorem defect_zero_iff [Fintype α] (t : InsertionTree α) (ht : TreeValid t) :
    totalDefect t = 0 ↔ singleLineage t := by
  induction t with
  | leaf => simp [totalDefect, singleLineage]
  | fork e f l r ihl ihr =>
      obtain ⟨he, hf, hl, hr⟩ := ht
      have ha := unit_product_bounds _ _
        ⟨sub_pos.mpr he.1.2, by linarith [he.1.1]⟩ (ancestral_mass_bounds l hl)
      have hb := unit_product_bounds _ _
        ⟨sub_pos.mpr hf.1.2, by linarith [hf.1.1]⟩ (ancestral_mass_bounds r hr)
      have hdl := defect_nonneg l hl
      have hdr := defect_nonneg r hr
      have hdab := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
      constructor
      · intro hz
        change totalDefect l + totalDefect r +
          (1 - (1 - e.xi) * ancestralMass l) * (1 - (1 - f.xi) * ancestralMass r) = 0 at hz
        have hzl : totalDefect l = 0 := by linarith
        have hzr : totalDefect r = 0 := by linarith
        have hprod : (1 - (1 - e.xi) * ancestralMass l) *
            (1 - (1 - f.xi) * ancestralMass r) = 0 := by linarith
        rcases mul_eq_zero.mp hprod with ha0 | hb0
        · exact Or.inl ⟨(branch_mass_one_iff e he l hl).mp (by linarith), (ihr hr).mp hzr⟩
        · exact Or.inr ⟨(branch_mass_one_iff f hf r hr).mp (by linarith), (ihl hl).mp hzl⟩
      · intro hs
        rcases hs with ⟨⟨he0, hil⟩, hsr⟩ | ⟨⟨hf0, hir⟩, hsl⟩
        · obtain ⟨hdl1, _, hdl0⟩ := inactive_masses l hil
          have hdr0 := (ihr hr).mpr hsr
          simp [totalDefect, he0, hdl1, hdl0, hdr0]
        · obtain ⟨hdr1, _, hdr0⟩ := inactive_masses r hir
          have hdl0 := (ihl hl).mpr hsl
          simp [totalDefect, hf0, hdr1, hdl0, hdr0]

/-- This theorem is about literal ordered alignments. It makes no claim about a homology quotient
that retains only one representative of incomparable insertion-column orderings. -/
theorem tree_ordered_normalized_iff [Fintype α] (t : InsertionTree α) (ht : TreeValid t)
    (p : ℝ) (hp : 0 ≤ p ∧ p < 1) (pi : α → ℝ)
    (hpi0 : ∀ i, 0 ≤ pi i) (hpi1 : (∑ i, pi i) = 1) :
    HasSum (wordLaw (terminalMass p t) (treeColumnWeight p pi t)) 1 ↔ singleLineage t := by
  have hC : 0 < terminalMass p t :=
    mul_pos (sub_pos.mpr hp.2) (ancestral_mass_bounds t ht).1
  rw [word_law_normalized_iff _ hC _ (tree_column_nonneg t ht p hp.1 pi hpi0),
    tree_column_sum t ht p pi hpi1, ← defect_zero_iff t ht]
  have hdef := defect_identity t
  dsimp [terminalMass] at hC ⊢
  constructor
  · rintro ⟨_, heq⟩; nlinarith
  · intro hz
    constructor <;> nlinarith

theorem tree_ordered_mass [Fintype α] (t : InsertionTree α) (ht : TreeValid t)
    (p : ℝ) (hp : 0 ≤ p ∧ p < 1) (pi : α → ℝ)
    (hpi0 : ∀ i, 0 ≤ pi i) (hpi1 : (∑ i, pi i) = 1)
    (hS : p * ancestralMass t + insertionMass t < 1) :
    HasSum (wordLaw (terminalMass p t) (treeColumnWeight p pi t))
      (1 + totalDefect t / (1 - p * ancestralMass t - insertionMass t)) := by
  have hC : 0 < terminalMass p t :=
    mul_pos (sub_pos.mpr hp.2) (ancestral_mass_bounds t ht).1
  have hh := word_law_hasSum _ hC.le _ (tree_column_nonneg t ht p hp.1 pi hpi0)
    (by simpa only [tree_column_sum t ht p pi hpi1] using hS)
  convert hh using 1
  rw [tree_column_sum t ht p pi hpi1]
  have hd : 1 - p * ancestralMass t - insertionMass t ≠ 0 := by linarith
  rw [show 1 - (p * ancestralMass t + insertionMass t) =
    1 - p * ancestralMass t - insertionMass t by ring]
  dsimp [terminalMass]
  field_simp [hd]
  nlinarith [defect_identity t]

theorem tree_ordered_diverges [Fintype α] (t : InsertionTree α) (ht : TreeValid t)
    (p : ℝ) (hp : p < 1) (pi : α → ℝ) (hpi : (∑ i, pi i) = 1)
    (hS : 1 ≤ p * ancestralMass t + insertionMass t) :
    ¬Summable (wordLaw (terminalMass p t) (treeColumnWeight p pi t)) := by
  apply word_law_not_summable _ (ne_of_gt
    (mul_pos (sub_pos.mpr hp) (ancestral_mass_bounds t ht).1))
  simpa only [tree_column_sum t ht p pi hpi] using hS

end ColumnNormalization
