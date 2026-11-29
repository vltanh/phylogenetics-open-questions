module
public import NormalizedMDC.Correction
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FunProp

@[expose] public section

noncomputable section
namespace NormalizedMDC
open NormalizedMDC.Tree
open scoped Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 0

def twoSidedCatScore (X Y a b c : ℝ) (s : Fin 15) : ℝ :=
  (if balanced (quartet s) then 1 else c) * score X Y a b s

def twoSidedBalScore (X Y a b c : ℝ) (s : Fin 15) : ℝ :=
  (if balanced (quartet s) then 1 else c) *
    mscBalanced X Y (fun g => geneWeight a b g * (dc g (quartet s) : ℝ))

theorem collapsed_kernel (X : ℝ) (f : Tree → ℝ) : msc X 1 f = mscBalanced X 1 f := by
  norm_num [msc, mscBalanced]

theorem collapsed_score (X a b c : ℝ) (s : Fin 15) :
    twoSidedCatScore X 1 a b c s = twoSidedBalScore X 1 a b c s := by
  unfold twoSidedCatScore score twoSidedBalScore
  rw [collapsed_kernel]

private theorem le_at_one {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, 0 < t → t < 1 → f t ≤ g t) : f 1 ≤ g 1 := by
  apply le_on_closure (s := Set.Ioo (0:ℝ) 1)
    (fun t ht => h t ht.1 ht.2) hf.continuousOn hg.continuousOn
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
  norm_num

private theorem cat_diag_continuous (a b c : ℝ) (s : Fin 15) :
    Continuous (fun t => twoSidedCatScore t t a b c s) := by
  unfold twoSidedCatScore score msc finish3 finish4
  fun_prop

private theorem bal_diag_continuous (a b c : ℝ) (s : Fin 15) :
    Continuous (fun t => twoSidedBalScore t t a b c s) := by
  unfold twoSidedBalScore mscBalanced finish3 finish4
  fun_prop

private theorem cat_edge_continuous (a b c X : ℝ) (s : Fin 15) :
    Continuous (fun t => twoSidedCatScore X t a b c s) := by
  unfold twoSidedCatScore score msc finish3 finish4
  fun_prop

private theorem bal_edge_continuous (a b c X : ℝ) (s : Fin 15) :
    Continuous (fun t => twoSidedBalScore X t a b c s) := by
  unfold twoSidedBalScore mscBalanced finish3 finish4
  fun_prop

theorem star_shape_gap (a b c : ℝ) :
    twoSidedCatScore 1 1 a b c trueTree - twoSidedCatScore 1 1 a b c rivalTree =
      ((25*a+10*b)*c-(20*a+8*b))/18 := by
  norm_num [twoSidedCatScore, score, msc, finish3, finish4, geneWeight,
    balanced, quartet, trueTree, rivalTree, dc, properClades, clades, cover, leaves, Finset.subset_iff]
  ring

theorem trichotomy_shape_gap (a b : ℝ) :
    twoSidedCatScore (1/2) 1 a b (4/5) trueTree -
      twoSidedCatScore (1/2) 1 a b (4/5) rivalTree = (2*b-3*a)/15 := by
  norm_num [twoSidedCatScore, score, msc, finish3, finish4, geneWeight,
    balanced, quartet, trueTree, rivalTree, dc, properClades, clades, cover, leaves, Finset.subset_iff]
  ring

/-- Two necessary cross-shape optimality comparisons over every positive branch length
already force the unique correction ratios. -/
theorem necessary_shape_ratios (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hcat : ∀ X Y : ℝ, 0 < X → X < 1 → 0 < Y → Y < 1 →
      twoSidedCatScore X Y a b c trueTree ≤ twoSidedCatScore X Y a b c rivalTree)
    (hbal : ∀ X Y : ℝ, 0 < X → X < 1 → 0 < Y → Y < 1 →
      twoSidedBalScore X Y a b c rivalTree ≤ twoSidedBalScore X Y a b c trueTree) :
    c = 4/5 ∧ 2*b = 3*a := by
  have hstarC := le_at_one (cat_diag_continuous a b c trueTree)
    (cat_diag_continuous a b c rivalTree)
    (fun t ht0 ht1 => hcat t t ht0 ht1 ht0 ht1)
  have hstarB := le_at_one (bal_diag_continuous a b c rivalTree)
    (bal_diag_continuous a b c trueTree)
    (fun t ht0 ht1 => hbal t t ht0 ht1 ht0 ht1)
  rw [← collapsed_score, ← collapsed_score] at hstarB
  have heq := le_antisymm hstarC hstarB
  have hs := star_shape_gap a b c
  rw [heq, sub_self] at hs
  have hf : (5*a+2*b)*(5*c-4) = 0 := by nlinarith
  have hfpos : 0 < 5*a+2*b := by positivity
  have hc : c = 4/5 := by
    have := (mul_eq_zero.mp hf).resolve_left (ne_of_gt hfpos)
    linarith
  have htriC := le_at_one (cat_edge_continuous a b c (1/2) trueTree)
    (cat_edge_continuous a b c (1/2) rivalTree)
    (fun t ht0 ht1 => hcat (1/2) t (by norm_num) (by norm_num) ht0 ht1)
  have htriB := le_at_one (bal_edge_continuous a b c (1/2) rivalTree)
    (bal_edge_continuous a b c (1/2) trueTree)
    (fun t ht0 ht1 => hbal (1/2) t (by norm_num) (by norm_num) ht0 ht1)
  rw [← collapsed_score, ← collapsed_score] at htriB
  have heq2 := le_antisymm htriC htriB
  rw [hc] at heq2
  have ht := trichotomy_shape_gap a b
  rw [heq2, sub_self] at ht
  exact ⟨hc, by linarith⟩

/-- Every positive scalar multiple of the forced shape ratios has the corrected
population objective. -/
theorem corrected_scaling_cat (X Y a : ℝ) (s : Fin 15) :
    twoSidedCatScore X Y a (3*a/2) (4/5) s = (a/10) * correctedScore X Y s := by
  cases h : balanced (quartet s) <;>
    simp only [twoSidedCatScore, score, correctedScore, correctedLoss, h] <;>
    simp [msc, finish3, finish4, geneWeight, balanced] <;> ring

theorem corrected_scaling_bal (X Y a : ℝ) (s : Fin 15) :
    twoSidedBalScore X Y a (3*a/2) (4/5) s = (a/10) * correctedBalancedScore X Y s := by
  cases h : balanced (quartet s) <;>
    simp only [twoSidedBalScore, correctedBalancedScore, correctedLoss, h] <;>
    simp [mscBalanced, finish3, finish4, geneWeight, balanced] <;> ring

/-- Complete classification of separable positive shape weights on four taxa:
weak true-tree optimality for both species-tree shapes, at all positive finite
branch lengths, is equivalent to the two forced ratios. -/
theorem shape_weight_classification (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ((∀ X Y : ℝ, 0 < X → X < 1 → 0 < Y → Y < 1 →
       ∀ s, twoSidedCatScore X Y a b c trueTree ≤ twoSidedCatScore X Y a b c s) ∧
     (∀ X Y : ℝ, 0 < X → X < 1 → 0 < Y → Y < 1 →
       ∀ s, twoSidedBalScore X Y a b c rivalTree ≤ twoSidedBalScore X Y a b c s)) ↔
      c = 4/5 ∧ 2*b = 3*a := by
  constructor
  · rintro ⟨hcat, hbal⟩
    exact necessary_shape_ratios a b c ha hb
      (fun X Y hX0 hX1 hY0 hY1 => hcat X Y hX0 hX1 hY0 hY1 rivalTree)
      (fun X Y hX0 hX1 hY0 hY1 => hbal X Y hX0 hX1 hY0 hY1 trueTree)
  · rintro ⟨rfl, hratio⟩
    have hb' : b = 3*a/2 := by linarith
    subst b
    constructor
    · intro X Y hX0 hX1 hY0 hY1 s
      rw [corrected_scaling_cat, corrected_scaling_cat]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (corrected_cat_minimizer_iff X Y hX0 hX1 hY0 hY1 trueTree).mpr rfl s
    · intro X Y hX0 hX1 hY0 hY1 s
      rw [corrected_scaling_bal, corrected_scaling_bal]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (corrected_bal_minimizer_iff X Y hX0 hX1 hY0 hY1 rivalTree).mpr rfl s

end NormalizedMDC
