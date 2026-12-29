module

public import AnomalyScore.Penalty
public import AnomalyScore.Start

@[expose] public section

open Phylogenetics Phylogenetics.RootedNetwork PhyloNetwork Phylogenetics.QuartetTests
open TreeOfBlobs Ectoblob Ectoblob.Remarks Ectoblob.Coarsening
open Finset Filter Topology

open scoped Classical

namespace AnomalyScore

variable {X : Type*} [Fintype X] [DecidableEq X]

variable {V E : Type*} {N : RootedNetwork V E X} {T : Finset (Finset X)}
  {w w' p : QuartetTree X → ℝ} {γ η ε : ℝ}

/-- `lem:support` At most one score contributes for each unordered quartet. -/
theorem support_error (hT : IsUnrootedTree T) (he : 0 ≤ ε)
    (hw : ∀ s, |w s - w' s| ≤ ε) :
    |quartetSupport w T - quartetSupport w' T| ≤ (Fintype.card X).choose 4 * ε := by
  let D := univ.filter (fun s : QuartetTree X => Displays T s)
  have hb : D.card ≤ (Fintype.card X).choose 4 := by
    rw [← card_univ, ← card_powersetCard]
    apply card_le_card_of_injOn QuartetTree.taxa
    · intro s _
      exact mem_powersetCard.mpr ⟨subset_univ _, s.card_taxa⟩
    · intro s hs t ht heq
      exact hT.displays_unique (mem_filter.mp hs).2 (mem_filter.mp ht).2 heq
  unfold quartetSupport
  rw [← sum_filter, ← sum_filter, ← sum_sub_distrib]
  calc
    _ ≤ ∑ s ∈ D, |w s - w' s| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s ∈ D, ε := sum_le_sum (fun s _ => hw s)
    _ = D.card * ε := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hb) he

theorem score_separation
    (hn : ∀ s : QuartetTree X, ∑ t ∈ treesOn s.taxa, p t = 1)
    (hl : ∀ s, Displays T s → LineNull p s)
    (hγ : 0 < γ) (hg : SourceGap T p γ) (ht : η < 3*γ^2) : Separation T (square p) η := by
  intro s hd t ht'
  have hsum := hn s
  rw [← add_sum_erase _ _ (mem_treesOn.mpr rfl : s ∈ treesOn s.taxa), ← s.alternatives_eq,
    sum_congr rfl (fun i hi => hl s hd i hi t ht'), sum_const, s.card_alternatives] at hsum
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hsum
  have hh := pow_le_pow_left₀ hγ.le (hg s hd t ht') 2
  rw [sq_abs] at hh
  unfold square
  linarith [centered_square_gap hsum]

/-- `thm:near` Every sufficiently accurate near optimum resolves the tree of blobs. -/
theorem near_resolves (hN : N.IsPhylogenetic)
    (hn : ∀ s : QuartetTree X, ∑ t ∈ treesOn s.taxa, p t = 1)
    (hl : ∀ s, Displays (treeOfBlobs N) s → LineNull p s)
    (hx : CutExchangeable N p) (hγ : 0 < γ) (hg : SourceGap (treeOfBlobs N) p γ)
    (he : 0 ≤ ε) (hw : ∀ s, |square p s - w s| ≤ ε) (hη : 0 ≤ η)
    (ht : 2 * (Fintype.card X).choose 4 * ε + η < 3 * γ^2) (hfit : Near w η T) :
    IsResolutionOf T (treeOfBlobs N) := by
  refine penalty (w := square p) hN (fun s => sq_nonneg _) ?_ (by positivity)
    (score_separation hn hl hγ hg ht) ⟨hfit.1,?_⟩
  · intro s s' a b ha hb hs' hcut
    exact congrArg centeredSquare (hx s s' a b ha hb hs' hcut)
  · intro U hu
    linarith [hfit.2 U hu,(abs_le.mp (support_error hu.isUnrootedTree he hw)).2,
      (abs_le.mp (support_error hfit.1 he hw)).1]

theorem plugin_range {m : ℕ} (hm : 0 < m) (ω : Fin m → BinaryGeneTree X)
    (s : QuartetTree X) : plugin ω s ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : 0 < (m : ℝ) := by positivity
  rw [plugin_eq]
  refine ⟨div_nonneg (sum_nonneg (fun i _ => (bit_mem s _).1)) hpos.le,
    (div_le_iff₀ hpos).mpr ?_⟩
  have hh := sum_le_sum (s := univ) (fun i _ => (bit_mem s (ω i)).2)
  simpa using hh

theorem source_range {dist : BinaryGeneTree X → ℝ} (hd : IsDist dist)
    (s : QuartetTree X) : displayCF dist Subtype.val s ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← bit_mean]
  refine ⟨sum_nonneg fun g _ => mul_nonneg (hd.1 g) (bit_mem s g).1, ?_⟩
  exact (sum_le_sum (fun g _ => mul_le_of_le_one_right (hd.1 g) (bit_mem s g).2)).trans_eq hd.2

/-- `lem:bias` The count correction is bounded uniformly over sample outcomes. -/
theorem unbiased_error {m : ℕ} (hm : 1 < m) (ω : Fin m → BinaryGeneTree X)
    (s : QuartetTree X) : |unbiased ω s - square (plugin ω) s| ≤ 9 / (4 * (m - 1 : ℝ)) := by
  have h : 1 < (m : ℝ) := by exact_mod_cast hm
  have h1 : 0 < (m : ℝ) - 1 := by linarith
  obtain ⟨hl,hu⟩ := plugin_range (by omega : 0 < m) ω s
  unfold unbiased square plugin
  rw [unbiased_plugin_difference h, abs_div, abs_of_pos h1]
  change |-9 * plugin ω s * (1 - plugin ω s)| / _ ≤ _
  field_simp
  rw [abs_neg,abs_of_nonneg (by nlinarith : 0 ≤ 9 * plugin ω s * (1 - plugin ω s))]
  nlinarith [sq_nonneg (2 * plugin ω s - 1)]

end AnomalyScore
