module
public import StarBias.Main

@[expose] public section
noncomputable section
namespace StarBiasChallenge
open StarBias
open scoped BigOperators

theorem class_exists (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∃ c : Fin 7, Class a c := by
  exact StarBias.class_exists a ha0 ha1

theorem class_kernel (a : ℝ) (c : Fin 7) (ha : Class a c) (g h t : Fin 15) :
    kernel a g h t = (kernelQ (representative c) g h t : ℝ) := by
  exact StarBias.class_kernel a c ha g h t

theorem representative_kernels_distinct :
    Function.Injective (fun c : Fin 7 => kernelQ (representative c)) := by
  exact StarBias.representative_kernels_distinct

theorem representative_kernel_probability : ∀ c : Fin 7, ∀ g h : Fin 15,
    (∀ t : Fin 15, 0 ≤ kernelQ (representative c) g h t) ∧
      (∑ t : Fin 15, kernelQ (representative c) g h t) = 1 := by
  exact StarBias.representative_kernel_probability

theorem cat_law_probability (X Y : ℝ) (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) :
    (∀ g : Fin 15, 0 ≤ catLaw X Y g) ∧ (∑ g : Fin 15, catLaw X Y g) = 1 := by
  exact StarBias.cat_law_probability X Y hX0 hX1 hY0 hY1

theorem bal_law_probability (X Y : ℝ) (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) :
    (∀ g : Fin 15, 0 ≤ balLaw X Y g) ∧ (∑ g : Fin 15, balLaw X Y g) = 1 := by
  exact StarBias.bal_law_probability X Y hX0 hX1 hY0 hY1

theorem caterpillar_identities (X Y : ℝ) :
    catSuccess 1 X Y / 3 + 2 * catSuccess 3 X Y / 3 - catSuccess 2 X Y = gainA X Y ∧
    catSuccess 5 X Y - catSuccess 3 X Y = gainB X Y ∧
    catSuccess 4 X Y = (catSuccess 3 X Y + catSuccess 5 X Y) / 2 := by
  exact StarBias.caterpillar_identities X Y

theorem balanced_identities (X Y : ℝ) :
    balSuccess 3 X Y = balSuccess 5 X Y ∧
    balSuccess 4 X Y = balSuccess 5 X Y ∧
    balSuccess 1 X Y / 3 + 2 * balSuccess 5 X Y / 3 = balSuccess 2 X Y := by
  exact StarBias.balanced_identities X Y

theorem gains_positive (X Y : ℝ) (hX0 : 0 < X) (hX1 : X < 1)
    (hY0 : 0 < Y) (hY1 : Y < 1) : 0 < gainA X Y ∧ 0 < gainB X Y := by
  exact StarBias.gains_positive X Y hX0 hX1 hY0 hY1

theorem randomized_dominance (X Y : ℝ) (hX0 : 0 < X) (hX1 : X < 1)
    (hY0 : 0 < Y) (hY1 : Y < 1) :
    catSuccess 2 X Y < weightedCat optimalWeights X Y ∧
    balSuccess 2 X Y = weightedBal optimalWeights X Y ∧
    weightedCat optimalWeights X Y - catSuccess 2 X Y = gainA X Y + (2/3)*gainB X Y := by
  exact StarBias.randomized_dominance X Y hX0 hX1 hY0 hY1

theorem high_dominates_intermediate (X Y : ℝ) (hX0 : 0 < X) (hX1 : X < 1)
    (hY0 : 0 < Y) (hY1 : Y < 1) :
    catSuccess 3 X Y < catSuccess 4 X Y ∧ catSuccess 4 X Y < catSuccess 5 X Y ∧
    balSuccess 3 X Y = balSuccess 4 X Y ∧ balSuccess 4 X Y = balSuccess 5 X Y := by
  exact StarBias.high_dominates_intermediate X Y hX0 hX1 hY0 hY1

theorem cone_gain (w : Fin 7 → ℝ) (hw : WeightLaw w) (hc : Cone w) (X Y : ℝ) :
    weightedCat w X Y - catSuccess 2 X Y =
      (3/2) * (w 3 + w 4 + w 5) * gainA X Y + (w 4/2 + w 5) * gainB X Y ∧
    weightedBal w X Y = balSuccess 2 X Y := by
  exact StarBias.cone_gain w hw hc X Y

theorem dominance_iff (w : Fin 7 → ℝ) (hw : WeightLaw w) :
    DominatesStandard w ↔ Cone w := by
  exact StarBias.dominance_iff w hw

theorem cone_vertices (w : Fin 7 → ℝ) (hw : WeightLaw w) (hc : Cone w) :
    w 2 + (3/2)*w 3 + (3/2)*w 4 + (3/2)*w 5 = 1 ∧
    (∀ i : Fin 4, 0 ≤ (![w 2,(3/2)*w 3,(3/2)*w 4,(3/2)*w 5] : Fin 4 → ℝ) i) ∧
    (∀ c : Fin 7, w c = w 2 * standardWeights c + (3/2)*w 3 * middleWeights c +
      (3/2)*w 4 * tieWeights c + (3/2)*w 5 * optimalWeights c) := by
  exact StarBias.cone_vertices w hw hc

theorem optimal_gap (w : Fin 7 → ℝ) (hw : WeightLaw w) (hc : Cone w) (X Y : ℝ) :
    weightedCat optimalWeights X Y - weightedCat w X Y =
      w 2 * (gainA X Y + (2/3)*gainB X Y) + w 3 * gainB X Y + (w 4/2)*gainB X Y := by
  exact StarBias.optimal_gap w hw hc X Y

theorem optimal_among_dominators (w : Fin 7 → ℝ) (hw : WeightLaw w)
    (hd : DominatesStandard w) (X Y : ℝ) (hX0 : 0 < X) (hX1 : X < 1)
    (hY0 : 0 < Y) (hY1 : Y < 1) :
    weightedCat w X Y ≤ weightedCat optimalWeights X Y ∧
    (weightedCat w X Y = weightedCat optimalWeights X Y ↔ w = optimalWeights) := by
  exact StarBias.optimal_among_dominators w hw hd X Y hX0 hX1 hY0 hY1

theorem permutations_complete : ∀ f : Fin 4 → Fin 4, Function.Bijective f →
    ∃ p : Fin 24, permutation p = f := by
  exact StarBias.permutations_complete

theorem relabel_topologies : ∀ p : Fin 24, Function.Bijective (relabelIndex p) ∧
    ∀ g : Fin 15, properClades (relabelTree p (quartet g)) =
      properClades (quartet (relabelIndex p g)) := by
  exact StarBias.relabel_topologies

theorem relabel_kernel : ∀ p : Fin 24, ∀ c : Fin 7, ∀ g h : Fin 15, ∀ s : Fin 2,
    kernelQ (representative c) (relabelIndex p g) (relabelIndex p h)
      (relabelIndex p (shapeTarget s)) = kernelQ (representative c) g h (shapeTarget s) := by
  exact StarBias.relabel_kernel

theorem relabeled_inference (p : Fin 24) (c : Fin 7) (law : Fin 15 → ℝ) (s : Fin 2) :
    renamedSuccess p c law s = success c law (shapeTarget s) := by
  exact StarBias.relabeled_inference p c law s

end StarBiasChallenge
