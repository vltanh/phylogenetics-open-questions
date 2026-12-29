module

public import ThreeBlob.Section

@[expose] public section

noncomputable section

open Finset Relation
open scoped Classical

namespace ThreeBlob

namespace Network

variable {V E : Type*} {N : Network V E} {u v x y z : V}
  {i j k : Port} {s t : V → Bool}

open MeasureTheory

variable [Fintype V] [Fintype E]

/-- `thm:generic` Separation holds almost everywhere in any injective ambient coordinates. -/
theorem generic_projection (N : Network V E) (b : E → ℝ) {B : Type*} [Fintype B]
    (u : {e // N.TreeArc e} ↪ B) :
    ∀ᵐ l : B → ℝ, N.Separated (N.metric b (l ∘ u)) := by
  unfold Separated
  refine ae_all_iff.mpr fun e => ae_all_iff.mpr fun (he : N.TreeArc e) =>
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun s => ae_all_iff.mpr fun t => ?_
  by_cases ha : N.arm s i e
  · by_cases hb : N.arm t i e
    · exact Filter.Eventually.of_forall (fun _ _ _ => hb)
    let f := fun l : N.Free => N.Length (N.metric b l) s i - N.Length (N.metric b l) t i
    let π := fun l : B → ℝ => l ∘ u
    have hπ : Continuous π := continuous_pi fun d => continuous_apply (u d)
    have h : ∀ᵐ l, f (π l) ≠ 0 := by
      apply section_null _ (((N.continuous_length b s i).sub (N.continuous_length b t i)).comp hπ)
        (Pi.single (u ⟨e,he⟩) 1)
      intro x
      have hshift (c : ℝ) : π (x + c • Pi.single (u ⟨e,he⟩) (1 : ℝ)) =
          π x + c • Pi.single ⟨e,he⟩ (1 : ℝ) := by
        funext y
        simp [π,Pi.single_apply]
      apply Set.Subsingleton.finite
      intro c hc d hd
      simp only [Set.mem_ofPred_eq,Function.comp_apply,hshift,Pi.sub_apply,N.move_length b he,indicator,ite_eq_left ha,ite_eq_right hb,
        mul_one,mul_zero] at hc hd
      linarith
    filter_upwards [h] with l hl heq _
    exact (hl (sub_eq_zero.mpr heq)).elim
  exact Filter.Eventually.of_forall (fun _ _ hs => (ha hs).elim)

/-- `thm:generic` The tree lengths generically separate arm incidences. -/
theorem generic_lengths (N : Network V E) (b : E → ℝ) :
    ∀ᵐ l : N.Free, N.Separated (N.metric b l) :=
  N.generic_projection b (Function.Embedding.refl _)

/-- `cor:dt` Interior inheritance gives strictly positive switching weights. -/
theorem switching_positive {g : V → ℝ} (hg : ∀ x, 0 < g x ∧ g x < 1)
    (s : V → Bool) : 0 < switchingWeight g s := by
  apply prod_pos
  intro x _
  split
  · exact (hg _).1
  exact sub_pos.mpr (hg _).2

/-- `cor:dt` The independent parental law sums to one. -/
theorem switching_normalized (g : V → ℝ) : ∑ s, switchingWeight g s = 1 := by
  let p := fun x (b : Bool) => if b then g x else 1 - g x
  change (∑ s : V → Bool, ∏ x, p x (s x)) = 1
  rw [← Fintype.prod_sum (κ := fun _ => Bool) p]
  apply prod_eq_one
  intro x _
  simp [p]

/-- `thm:generic` One full-measure length set works for every positive switching law. -/
theorem metric_identification (N : Network V E) (b : E → ℝ) :
    ∀ᵐ l : N.Free, ∀ w : (V → Bool) → ℝ, (∀ s, 0 < w s) →
      (Rectangular (N.support (N.metric b l) w) ↔ N.Star) := by
  filter_upwards [N.generic_lengths b] with l hl w hp
  exact N.detects hp hl

/-- `cor:dt` The metric DT support identifies central status at arbitrary level. -/
theorem dt_identification (N : Network V E) (b : E → ℝ) :
    ∀ᵐ l : N.Free, ∀ g : V → ℝ, (∀ x, 0 < g x ∧ g x < 1) →
      (∑ s, switchingWeight g s) = 1 ∧
      (Rectangular (N.support (N.metric b l) (switchingWeight g)) ↔ N.Star) := by
  filter_upwards [N.metric_identification b] with l hl g hg
  exact ⟨switching_normalized g,hl _ (switching_positive hg)⟩

end Network

end ThreeBlob
