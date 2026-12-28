module

public import CubeHMM.BeamDefs

@[expose] public section

namespace CubeHMM

variable {I S : Type*} [Fintype S]

theorem channel_mono (A : S → S → ℝ) (hA : ∀ s t, 0 ≤ A s t) (f g : S → ℝ)
    (h : ∀ t, 0 ≤ f t ∧ f t ≤ g t) (s : S) :
    0 ≤ (∑ t, A s t * f t) ∧ (∑ t, A s t * f t) ≤ ∑ t, A s t * g t := by
  exact ⟨Finset.sum_nonneg (fun t _ => mul_nonneg (hA s t) (h t).1),
    Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (h t).2 (hA s t))⟩

theorem prune_mono (T : Backbone I S) (hT : nonnegativeTree T) (f g : I → S → ℝ)
    (h : ∀ i t, 0 ≤ f i t ∧ f i t ≤ g i t) (s : S) :
    0 ≤ prune f T s ∧ prune f T s ≤ prune g T s := by
  induction T generalizing s with
  | tip i => exact h i s
  | join A B l r il ir =>
    obtain ⟨hA, hB, hl, hr⟩ := hT
    have hb := channel_mono A hA _ _ (il hl) s
    have hc := channel_mono B hB _ _ (ir hr) s
    exact ⟨mul_nonneg hb.1 hc.1, mul_le_mul hb.2 hc.2 hc.1 (hb.1.trans hb.2)⟩

theorem root_mono (w : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    (T : Backbone I S) (hT : nonnegativeTree T) (f g : I → S → ℝ)
    (h : ∀ i t, 0 ≤ f i t ∧ f i t ≤ g i t) : rootScore w T f ≤ rootScore w T g := by
  exact Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (prune_mono T hT f g h s).2 (hw s)

/-- Conditional extrema at each binary switching component give bounds for every code. -/
theorem backbone_interval (w : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    (T : Backbone I S) (hT : nonnegativeTree T)
    (m : I → Bool → S → ℝ) (hm : ∀ i b t, 0 ≤ m i b t) (x : Cube I) :
    rootScore w T (fun i s => min (m i false s) (m i true s)) ≤
      rootScore w T (fun i s => m i (x i) s) ∧
    rootScore w T (fun i s => m i (x i) s) ≤
      rootScore w T (fun i s => max (m i false s) (m i true s)) := by
  constructor
  · apply root_mono w hw T hT
    intro i t
    exact ⟨le_min (hm _ _ _) (hm _ _ _), by cases x i <;> simp⟩
  · apply root_mono w hw T hT
    intro i t
    exact ⟨hm _ _ _, by cases x i <;> simp⟩

end CubeHMM
