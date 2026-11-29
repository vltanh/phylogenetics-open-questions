import CladeLengths.Defs

namespace CladeLengths
open Finset

/-- Oriented pairs count each possible Kingman merger twice, so their ratio
is exactly the probability of a first merger avoiding the focal lineage. -/
theorem safe_ratio_formula (n : ℕ) : safeRatio n = (n + 1 : ℝ) / (n + 3 : ℝ) := by
  unfold safeRatio rootSafePairs rootPairs
  simp only [offDiag_card, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin, ← Nat.mul_sub_one]
  have h1 : n + 3 - 1 = n + 2 := by omega
  have h2 : n + 3 - 1 - 1 = n + 1 := by omega
  simp only [h1, show n + 2 - 1 = n + 1 by omega]
  push_cast
  have hn : (n + 2 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem root_survival_formula (n : ℕ) :
    rootSurvival n = 2 / ((n + 2 : ℝ) * (n + 1 : ℝ)) := by
  induction n with
  | zero => norm_num [rootSurvival]
  | succ n ih =>
    rw [rootSurvival, safe_ratio_formula, ih]
    push_cast
    have h1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (n + 2 : ℝ) ≠ 0 := by positivity
    have h3 : (n + 3 : ℝ) ≠ 0 := by positivity
    field_simp
    ring

theorem root_survival_pos (n : ℕ) : 0 < rootSurvival n := by
  rw [root_survival_formula]
  positivity

theorem root_survival_le_one (n : ℕ) : rootSurvival n ≤ 1 := by
  rw [root_survival_formula]
  have hden : 0 < (n + 2 : ℝ) * (n + 1 : ℝ) := by positivity
  apply (div_le_iff₀ hden).mpr
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem root_lineage_count {ι : Type*} [Fintype ι] (b : ι → Bool) (s : ℕ) :
    Fintype.card (RootLineage b s) = Fintype.card ι + s + splitCount b := by
  classical
  simp only [RootLineage, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  have eq : (∑ i, if b i then 2 else 1) = Fintype.card ι + splitCount b := by
    calc
      (∑ i, if b i then 2 else 1) = ∑ i, (1 + if b i then 1 else 0) := by
        apply sum_congr rfl
        intro i _
        cases b i <;> rfl
      _ = Fintype.card ι + splitCount b := by
        simp [sum_add_distrib, splitCount]
  rw [eq]
  omega

theorem root_weight_formula {ι : Type*} [Fintype ι] (s : ℕ)
    (hbase : 2 ≤ Fintype.card ι + s) (b : ι → Bool) :
    rootWeight s b = 2 / ((Fintype.card ι + s + splitCount b : ℕ) : ℝ) /
      ((Fintype.card ι + s + splitCount b - 1 : ℕ) : ℝ) := by
  unfold rootWeight
  rw [root_survival_formula]
  have h : 2 ≤ Fintype.card ι + s + splitCount b := by omega
  have h1 : Fintype.card ι + s + splitCount b - 2 + 2 =
      Fintype.card ι + s + splitCount b := by omega
  have h2 : Fintype.card ι + s + splitCount b - 2 + 1 =
      Fintype.card ι + s + splitCount b - 1 := by omega
  have hc1 : ((Fintype.card ι + s + splitCount b - 2 : ℕ) : ℝ) + 2 =
      ((Fintype.card ι + s + splitCount b : ℕ) : ℝ) := by exact_mod_cast h1
  have hc2 : ((Fintype.card ι + s + splitCount b - 2 : ℕ) : ℝ) + 1 =
      ((Fintype.card ι + s + splitCount b - 1 : ℕ) : ℝ) := by exact_mod_cast h2
  rw [hc1, hc2]
  exact div_mul_eq_div_div _ _ _

theorem root_weight_pos {ι : Type*} [Fintype ι] (s : ℕ) (b : ι → Bool) :
    0 < rootWeight s b := root_survival_pos _

/-- A pre-root cherry containing the omitted tip prevents its complement
from being a gene clade. This uses actual tip sets and the anchor. -/
theorem merged_cherry_blocks_deletion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) (anchor : Fin s) (i : ι) :
    ¬cladeCompatible (cherryBlock s i)
      (univ.erase (Sum.inl (i, false) : StarTaxon ι s)) := by
  intro h
  rcases h with sub | sub | dis
  · have bad := sub (show Sum.inl (i, false) ∈ cherryBlock s i by simp [cherryBlock])
    exact (mem_erase.mp bad).1 rfl
  · have hb : Sum.inr anchor ∈ (univ.erase (Sum.inl (i, false) : StarTaxon ι s)) := by simp
    have bad := sub hb
    simpa [cherryBlock] using bad
  · have hm : Sum.inl (i, true) ∈ cherryBlock s i := by simp [cherryBlock]
    have hc : Sum.inl (i, true) ∈ (univ.erase (Sum.inl (i, false) : StarTaxon ι s)) := by simp
    exact disjoint_left.mp dis hm hc

end CladeLengths
