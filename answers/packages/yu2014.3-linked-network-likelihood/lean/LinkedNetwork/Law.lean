module

public import LinkedNetwork.Core

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

variable {α E : Type} {K : Op α} {F G : α → ℝ} {d : ℝ}

lemma Law.unit (hK : Law K) (h : unitPay F) : unitPay (K F) := by
  intro s
  have lo := hK.mono (F := fun _ => 0) (fun x => (h x).1) s
  have hi := hK.mono (G := fun _ => 1) (fun x => (h x).2) s
  rw [hK.const] at lo hi
  exact ⟨lo, hi⟩

lemma Law.comp (hK : Law K) {J : Op α} (hJ : Law J) : Law (fun F => K (J F)) where
  mono h := hK.mono (hJ.mono h)
  const a s := by rw [show J (fun _ => a) = (fun _ => a) from funext (hJ.const a), hK.const]
  add A B s := by rw [funext (hJ.add A B), hK.add]

lemma Law.iter (hK : Law K) (n : ℕ) : Law (steps K n) := by
  induction n with
  | zero => exact ⟨fun h x => h x, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | succ n ih => exact hK.comp ih

lemma Law.sum (hK : Law K) (S : Finset E) (H : E → α → ℝ) (s : α) :
    K (fun y => ∑ i ∈ S, H i y) s = ∑ i ∈ S, K (H i) s := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty, hK.const]
  | insert i S hi ih => simp only [sum_insert hi, hK.add, ih]

lemma Law.shift (hK : Law K) (h : ∀ x, F x ≤ G x + d) (s : α) : K F s ≤ K G s + d := by
  have t := hK.mono (G := fun y => G y + d) h s
  rwa [hK.add G (fun _ => d), hK.const] at t

/-- `lem:contract` A finite averaging step preserves unit payoffs and uniform error bounds. -/
theorem Proof.contract {α : Type} {K : Op α} {F G : α → ℝ} {d : ℝ}
    (hK : Law K) (hF : unitPay F) (h : ∀ x, |F x - G x| ≤ d) :
    unitPay (K F) ∧ ∀ s, |K F s - K G s| ≤ d := by
  refine ⟨hK.unit hF, fun s => abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · apply sub_le_iff_le_add'.mpr
    exact hK.shift (fun x => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h x)).1) s
  · apply sub_le_iff_le_add'.mpr
    exact hK.shift (fun x => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h x)).2) s

lemma move_law (f : α → α) : Law (move f) :=
  ⟨fun h x => h (f x), fun _ _ => rfl, fun _ _ _ => rfl⟩

lemma coin_law {g : ℝ} (hg : g ∈ Set.Icc (0:ℝ) 1) (f h : α → α) : Law (coin g f h) where
  mono e s := add_le_add (mul_le_mul_of_nonneg_left (e _) hg.1)
    (mul_le_mul_of_nonneg_left (e _) (sub_nonneg.mpr hg.2))
  const a s := by unfold coin; ring
  add F G s := by unfold coin; ring

lemma draw_law [Fintype E] {w : E → ℝ} (hw : ∀ i, 0 ≤ w i) (ht : 0 < ∑ i, w i)
    (f : E → α → α) : Law (draw w f) where
  mono h s := div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (hw i)) ht.le
  const a s := by
    unfold draw
    rw [← Finset.sum_mul, mul_comm, mul_div_cancel_right₀ _ ht.ne']
  add F G s := by simp only [draw, mul_add, sum_add_distrib, add_div]

lemma step_add (K : Op α) (n m : ℕ) (F : α → ℝ) : steps K (n+m) F =
    steps K n (steps K m F) := by
  induction n with
  | zero => simp only [zero_add, steps, id_eq]
  | succ n ih => simp only [Nat.succ_add, steps, ih]

end
end LinkedNetwork
