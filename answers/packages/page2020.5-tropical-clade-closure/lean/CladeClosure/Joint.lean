import CladeClosure.Policies
import CladeClosure.Costs

namespace CladeClosure

variable {K I X : Type*} [Fintype I] [Nonempty I] [Fintype X] [DecidableEq X]

theorem tropical_height (U : I → Dissimilarity X) (weights : I → ℝ)
    {C : Finset X} (hC : HasPair C) :
    height (tropical U weights) C hC = finiteMax (fun j => weights j + height (U j) C hC) := by
  apply le_antisymm
  · apply height_le
    intro a ha b hb hab
    apply finiteMax_le
    intro j
    have hi := internal_le_height (U j) hC ha hb hab
    have hj := le_finiteMax (fun j => weights j + height (U j) C hC) j
    linarith
  · apply finiteMax_le
    intro j
    obtain ⟨a, ha, b, hb, hab, heq⟩ := height_attained (U j) hC
    have hterm := le_finiteMax (fun i => weights i + U i a b) j
    have hheight := internal_le_height (tropical U weights) hC ha hb hab
    change weights j + U j a b ≤ tropical U weights a b at hterm
    rw [heq]
    linarith

theorem separation_lower_iff (u : Dissimilarity X) (Q : CladeQuery X) (δ : ℝ) :
    δ ≤ separation u Q.taxa Q.hasPair Q.proper ↔
      ∀ p ∈ crossPairs Q.taxa, height u Q.taxa Q.hasPair + δ ≤ u p.1 p.2 := by
  constructor
  · intro h p hp
    have hi := Finset.inf'_le (fun p : X × X => u p.1 p.2) hp
    unfold separation at h
    linarith
  · intro h
    have hi : height u Q.taxa Q.hasPair + δ ≤
        (crossPairs Q.taxa).inf' (crossPairs_nonempty Q.hasPair Q.proper)
          (fun p => u p.1 p.2) := by
      apply Finset.le_inf'
      intro p hp
      exact h p hp
    unfold separation
    linarith

theorem joint_margin_equivalence (U : I → Dissimilarity X) (Q : K → CladeQuery X)
    (weights : I → ℝ) (δ : ℝ) :
    (∀ k, δ ≤ separation (tropical U weights) (Q k).taxa (Q k).hasPair (Q k).proper) ↔
      MatrixMargin (jointA U Q) (jointB U Q) δ weights := by
  constructor
  · intro h r
    have hr := (separation_lower_iff (tropical U weights) (Q r.1) δ).mp (h r.1)
      r.2.1 r.2.2
    rw [tropical_height] at hr
    exact hr
  · intro h k
    apply (separation_lower_iff (tropical U weights) (Q k) δ).mpr
    intro p hp
    have hr := h (⟨k, ⟨p, hp⟩⟩ : JointRow Q)
    change finiteMax (fun j => weights j + height (U j) (Q k).taxa (Q k).hasPair) + δ ≤
      tropical U weights p.1 p.2 at hr
    rw [← tropical_height] at hr
    exact hr

theorem joint_clades_equivalence (U : I → Dissimilarity X) (Q : K → CladeQuery X)
    (weights : I → ℝ) :
    (∀ k, IsClade (tropical U weights) (Q k).taxa) ↔
      StrictMatrix (jointA U Q) (jointB U Q) weights := by
  constructor
  · intro h r
    have hr := (clade_iff_height (tropical U weights) (Q r.1).hasPair).mp (h r.1)
    have hp := r.2.2
    simp only [crossPairs, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_univ, true_and] at hp
    have hh := hr r.2.1.1 hp.1 r.2.1.2 hp.2
    rw [tropical_height] at hh
    exact hh
  · intro h k
    apply (clade_iff_height (tropical U weights) (Q k).hasPair).mpr
    intro x hx y hy
    let r : JointRow Q := ⟨k, ⟨(x,y), by simp [crossPairs, hx, hy]⟩⟩
    have hr := h r
    change finiteMax (fun j => weights j + height (U j) (Q k).taxa (Q k).hasPair) <
      tropical U weights x y at hr
    rw [← tropical_height] at hr
    exact hr

theorem exact_joint_optimum [Fintype K] [Nonempty K] [DecidableEq I]
    (U : I → Dissimilarity X) (Q : K → CladeQuery X) (δ : ℝ) :
    (∃ weights, ∀ k, δ ≤ separation (tropical U weights) (Q k).taxa (Q k).hasPair (Q k).proper) ↔
      δ ≤ matrixOptimum (jointA U Q) (jointB U Q) := by
  constructor
  · rintro ⟨weights, weightCondition⟩
    exact (exact_matrix_optimum _ _ δ).mp
      ⟨weights, (joint_margin_equivalence U Q weights δ).mp weightCondition⟩
  · intro h
    obtain ⟨weights, weightCondition⟩ := (exact_matrix_optimum _ _ δ).mpr h
    exact ⟨weights, (joint_margin_equivalence U Q weights δ).mpr weightCondition⟩

theorem joint_realizability [Fintype K] [Nonempty K] [DecidableEq I]
    (U : I → Dissimilarity X) (Q : K → CladeQuery X) :
    (∃ weights, ∀ k, IsClade (tropical U weights) (Q k).taxa) ↔
      0 < matrixOptimum (jointA U Q) (jointB U Q) := by
  constructor
  · rintro ⟨weights, weightCondition⟩
    exact (strict_iff_positive_optimum _ _).mp
      ⟨weights, (joint_clades_equivalence U Q weights).mp weightCondition⟩
  · intro h
    obtain ⟨weights, weightCondition⟩ := (strict_iff_positive_optimum _ _).mpr h
    exact ⟨weights, (joint_clades_equivalence U Q weights).mpr weightCondition⟩

end CladeClosure
