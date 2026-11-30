module
public import StrideConsistency.History

@[expose] public section
namespace StrideConsistency
variable {α : Type*} [DecidableEq α]

namespace Tree

theorem tips_positive (s : Tree α) : 0 < s.tips := by
  induction s with
  | tip a => simp [tips]
  | fork l r ihl ihr => simp only [tips]; omega

theorem innerNodes_add_one (g : Tree α) : g.innerNodes + 1 = g.tips := by
  induction g with
  | tip a => simp [innerNodes, tips]
  | fork l r ihl ihr => simp only [innerNodes, tips]; omega

theorem tips_eq_taxa_card {s : Tree α} (valid : s.Valid) : s.tips = s.taxa.card := by
  induction s with
  | tip a => simp [tips, taxa]
  | fork l r ihl ihr =>
      simp only [tips, taxa, Finset.card_union_of_disjoint valid.2.2]
      rw [ihl valid.1, ihr valid.2.1]

theorem clades_card_bound (s : Tree α) : s.clades.card + 1 ≤ 2*s.tips := by
  induction s with
  | tip a => simp [clades, tips]
  | fork l r ihl ihr =>
      have h₁ := Finset.card_insert_le (l.taxa ∪ r.taxa) (l.clades ∪ r.clades)
      have h₂ := Finset.card_union_le l.clades r.clades
      simp only [clades, tips]
      omega

theorem blocks_card_bound {s : Tree α} (valid : s.Valid) : s.blocks.card ≤ 4*s.taxa.card := by
  have mem : s.taxa ∈ s.clades ∪ s.clades.image (fun C => s.taxa \ C) :=
    Finset.mem_union_left _ s.taxa_mem_clades
  rw [blocks, Finset.insert_eq_of_mem mem]
  have h₁ := Finset.card_union_le s.clades (s.clades.image (fun C => s.taxa \ C))
  have h₂ := Finset.card_image_le (s := s.clades) (f := fun C => s.taxa \ C)
  have h₃ := s.clades_card_bound
  rw [tips_eq_taxa_card valid] at h₃
  omega

end Tree

/-- Each call has a distinct node/pair/block key. The original detector's filters
    can only remove keys from this finite set. Root suppression removes one node. -/
theorem detector_count_bound {s g : Tree α} (valid : s.Valid)
    (accepted : Finset (Fin g.innerNodes × Fin 3 × {B // B ∈ s.blocks})) :
    accepted.card ≤ 12*s.taxa.card*g.tips := by
  have full := Finset.card_le_univ accepted
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at full
  have blocks := Tree.blocks_card_bound valid
  have nodes := g.innerNodes_add_one
  have hn : g.innerNodes ≤ g.tips := by omega
  calc
    accepted.card ≤ g.innerNodes*(3*s.blocks.card) := full
    _ ≤ g.innerNodes*(3*(4*s.taxa.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 blocks)
    _ ≤ g.tips*(3*(4*s.taxa.card)) := Nat.mul_le_mul_right _ hn
    _ = 12*s.taxa.card*g.tips := by ring

namespace TimedTree

theorem tips_positive (g : TimedTree) : 0 < g.tips := by
  induction g with
  | tip t => simp [tips]
  | fork t l r ihl ihr => simp only [tips]; omega

/-- A lineage at any time has a surviving descendant tip; this tree induction is
    the integrated version, and permits arbitrary nonnegative edge lengths. -/
theorem length_le_height_mul_tips (g : TimedTree) (nonnegative : g.Nonnegative) :
    g.length ≤ g.height*g.tips := by
  induction g with
  | tip t => simp [length, height, tips]
  | fork t l r ihl ihr =>
      have hl := ihl nonnegative.2.1
      have hr := ihr nonnegative.2.2
      have hlt := l.tips_positive
      have hrt := r.tips_positive
      have hn : (1:ℝ) ≤ (l.tips:ℝ)+(r.tips:ℝ) := by exact_mod_cast (by omega : 1 ≤ l.tips+r.tips)
      have hlmax : l.height*(l.tips:ℝ) ≤ max l.height r.height*(l.tips:ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have hrmax : r.height*(r.tips:ℝ) ≤ max l.height r.height*(r.tips:ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      have hstem := mul_le_mul_of_nonneg_left hn nonnegative.1
      simp only [length, height, tips, Nat.cast_add]
      nlinarith

theorem length_le_time_mul_tips (g : TimedTree) (nonnegative : g.Nonnegative)
    {H : ℝ} (time : g.height ≤ H) : g.length ≤ H*g.tips := by
  exact (g.length_le_height_mul_tips nonnegative).trans
    (mul_le_mul_of_nonneg_right time (by positivity))

end TimedTree
end StrideConsistency
