module

public import ConfidenceQDS.Threshold

@[expose] public section
namespace ConfidenceQDS

theorem decode_budget {E : Type*} [Fintype E] (w : Slot E → ℝ) (hw : ∀ j, 0 ≤ w j)
    (y : Slot E → Fin 4) (q : Fin 3) (a : E → Placement) (B : ℝ)
    (hs : Separable w B) (hb : totalLoss w y q a ≤ B)
    (r : Fin 3) (hr : IsMinimum w y r) : r = q := by
  have hq := (score_le_loss w y q a).trans hb
  exact (exact_budget_criterion w hw B).mp hs y r q ((hr q).trans hq) hq

theorem restrict_loss {A E : Type*} [Fintype A] [Fintype E] (w : A → ℝ)
    (hw : ∀ j, 0 ≤ w j) (index : Slot E → A) (hi : Function.Injective index)
    (label : Slot E → Fin 3 → Fin 4) (y z : A → Fin 3) (q : Fin 3) (a : E → Placement)
    (ht : localView index label z = neighborhood q a) :
    totalLoss (w ∘ index) (localView index label y) q a ≤ reportLoss w y z := by
  classical
  rw [loss_by_slot]
  let f (j : A) := mismatch (w j) (y j) (z j)
  calc
    _ ≤ ∑ j, f (index j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← ht]
      by_cases h : y (index j) = z (index j)
      · simp [f, localView, h, mismatch]
      simp only [f, localView, Function.comp_apply, mismatch, h, ite_false]
      by_cases he : label j (y (index j)) = label j (z (index j))
      · simp [he, hw]
      simp [he]
    _ = ∑ j ∈ Finset.univ.image index, f j := (Finset.sum_image hi.injOn).symm
    _ ≤ _ := by
      unfold reportLoss
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro j _ _
      unfold f mismatch
      split
      · exact le_rfl
      exact hw _

theorem matrix_recovery {A E X : Type*} [Fintype A] [Fintype E] [Fintype X] [DecidableEq X]
    (o : A → Fin 4 → X) (w : A → ℝ) (hw : ∀ j, 0 ≤ w j)
    (index : A → Slot E → A) (hi : ∀ t, Function.Injective (index t))
    (label : A → Slot E → Fin 3 → Fin 4)
    (y z r : A → Fin 3) (a : A → E → Placement) (B : ℝ)
    (ht : ∀ t, localView (index t) (label t) z = neighborhood (z t) (a t))
    (hs : ∀ t, Separable (w ∘ index t) B) (hb : reportLoss w y z ≤ B)
    (hr : ∀ t, IsMinimum (w ∘ index t) (localView (index t) (label t) y) (r t)) :
    r = z ∧ quartetMatrix o r = quartetMatrix o z := by
  have eq : r = z := by
    funext t
    have h := restrict_loss w hw (index t) (hi t) (label t) y z _ _ (ht t)
    exact decode_budget _ (fun j => hw _) _ _ _ B (hs t) (h.trans hb) (r t) (hr t)
  exact ⟨eq, congrArg (quartetMatrix o) eq⟩

theorem unweighted_recovery {A E X : Type*} [Fintype A] [Fintype E] [Fintype X] [DecidableEq X]
    (o : A → Fin 4 → X) (index : A → Slot E → A) (hi : ∀ t, Function.Injective (index t))
    (label : A → Slot E → Fin 3 → Fin 4)
    (y z r : A → Fin 3) (a : A → E → Placement)
    (ht : ∀ t, localView (index t) (label t) z = neighborhood (z t) (a t))
    (hb : 2 * reportLoss (fun _ => 1) y z < (Fintype.card E : ℝ) + 1)
    (hr : ∀ t, IsMinimum (fun _ => 1) (localView (index t) (label t) y) (r t)) :
    r = z ∧ quartetMatrix o r = quartetMatrix o z := by
  have hs : Separable (fun _ : Slot E => 1) (reportLoss (fun _ => 1) y z) :=
    half_mass _ _ (hb.trans_eq unit_mass.symm)
  exact matrix_recovery o (fun _ => 1) (fun _ => zero_le_one) index hi label y z r a _
    ht (fun _ => hs) le_rfl hr

theorem certificate {A E : Type*} [Fintype A] [Fintype E] (w : A → ℝ)
    (hw : ∀ j, 0 ≤ w j) (index : A → Slot E → A) (hi : ∀ t, Function.Injective (index t))
    (label : A → Slot E → Fin 3 → Fin 4)
    (y z r : A → Fin 3) (a : A → E → Placement)
    (ht : ∀ t, localView (index t) (label t) z = neighborhood (z t) (a t))
    (hc : ∀ t q, q ≠ r t → reportLoss w y r <
      localScore (w ∘ index t) (localView (index t) (label t) y) q)
    (hne : z ≠ r) : reportLoss w y r < reportLoss w y z := by
  obtain ⟨t, h⟩ := Function.ne_iff.mp hne
  exact (hc t _ h).trans_le ((score_le_loss _ _ _ _).trans
    (restrict_loss w hw _ (hi t) _ y z _ _ (ht t)))

end ConfidenceQDS
