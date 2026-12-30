module

public import IndependentSwitching.Mutation

@[expose] public section
namespace IndependentSwitching

section

open Finset

universe u
variable {X : Type u} [DecidableEq X]

private theorem constant_length_value (w : List (Peel X)) (c : ℝ) :
    resolutionMean w (fun _ => c) = c := by
  simpa using resolution_affine w (fun _ => 0) 0 c

private theorem length_bound (w : List (Peel X)) (x y : X) (f : ℕ → ℝ)
    (hf : ∀ n, 2 ≤ n → f n = 0) :
    resolutionMean w (fun d => f (d x y)) = 0 := by
  induction w generalizing x y f with
  | nil => exact hf 4 (by decide)
  | cons t w ih =>
    have shift (a b : X) (i : ℕ) : resolutionMean w (fun d => f (d a b+i)) = 0 :=
      ih a b (fun n => f (n+i)) (fun _ hn => hf _ (by omega))
    have off (s : Bool) :
        resolutionMean w ((fun d => f (d x y)) ∘ insertDistances t s) = 0 := by
      simp only [Function.comp_def, insertDistances]
      split_ifs <;>
        first | exact shift _ _ _
              | exact ih _ _ _ hf
              | rw [constant_length_value]; exact hf _ (by omega)
    rw [resolutionMean]
    cases ht : t.hybrid <;> norm_num [off]

private theorem short_value (w : List (Peel X)) (x y : X) (f : ℕ → ℝ)
    (hf : ∀ n, 3 ≤ n → f n = 0) :
    resolutionMean w (fun d => f (d x y)) = 0 ∨
      resolutionMean w (fun d => f (d x y)) = f 2 := by
  induction w generalizing x y with
  | nil => exact .inl (hf 4 (by decide))
  | cons t w ih =>
    have shift (a b : X) (i : ℕ) (hi : 1 ≤ i) :
        resolutionMean w (fun d => f (d a b+i)) = 0 :=
      length_bound w a b (fun n => f (n+i)) (fun _ hn => hf _ (by omega))
    rw [resolutionMean]
    by_cases hm : x = t.a ∧ y = t.b ∨ x = t.b ∧ y = t.a
    · cases ht : t.hybrid
      · right
        simp [Function.comp_def, insertDistances, hm, ht, constant_length_value]
      · left
        simp [Function.comp_def, insertDistances, hm, ht, constant_length_value, hf 3 (by decide),
          shift x y 2 (by decide)]
    by_cases h : x = t.b ∨ y = t.b ∨ x = t.a ∨ y = t.a
    · have off (s : Bool) :
          resolutionMean w ((fun d => f (d x y)) ∘ insertDistances t s) = 0 := by
        simp only [Function.comp_def, insertDistances, ite_eq_right hm]
        split_ifs <;> first | exact shift _ _ _ (by omega) | tauto
      left
      cases ht : t.hybrid <;> norm_num [off]
    push Not at h
    obtain ⟨xb,yb,xa,ya⟩ := h
    have off (s : Bool) :
        (fun d => f (d x y)) ∘ insertDistances t s = fun d => f (d x y) := by
      funext d
      simp [insertDistances,xb,yb,xa,ya]
    cases ht : t.hybrid <;> simp [off] <;> simpa using ih x y

private theorem fidelity_le {w v : List (Peel X)} {S : Set X}
    {pick : Set (X × X) → X × X} {z q : ℝ}
    (ow : orderedHistory pick S w) (hw : w ≠ []) (hz : 0 < z) (hz' : z < 1)
    (hq : 0 < q) (hq' : q < 1)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ f : ℝ → ℝ,
      resolutionMean w (fun d => f (z ^ d x y)) =
      resolutionMean v (fun d => f (q ^ d x y))) :
    z ≤ q := by
  classical
  by_contra! hqz
  cases w with
  | nil => contradiction
  | cons t w =>
    rw [orderedHistory] at ow
    obtain ⟨ha,hb,hab,_⟩ := ow
    have lt (m n : ℕ) (hm : 0 < m) (hn : m ≤ n) : q ^ n < z ^ m :=
      lt_of_le_of_lt ((pow_right_strictAnti₀ hq hq').antitone hn)
        (pow_lt_pow_left₀ hqz hq.le hm.ne')
    cases ht : t.hybrid with
    | false =>
      let f : ℝ → ℝ := fun x => if x = z ^ 2 then 1 else 0
      have e := h t.a ha t.b hb hab f
      have hv := length_bound v t.a t.b (fun n => f (q ^ n)) (fun n hn =>
        ite_eq_right (lt 2 n (by decide) hn).ne)
      rw [resolutionMean, hv] at e
      simp [f, Function.comp_def, insertDistances, ht, constant_length_value] at e
    | true =>
      let f : ℝ → ℝ := fun x => if x = z ^ 3 then 1 else 0
      have e := h t.a ha t.b hb hab f
      have hv := short_value v t.a t.b (fun n => f (q ^ n)) (fun n hn =>
        ite_eq_right (lt 3 n (by decide) hn).ne)
      have hm := length_bound w t.a t.b (fun n => f (z ^ (n+2))) (by
        intro n hn
        exact ite_eq_right ((pow_right_strictAnti₀ hz hz') (show 3 < n + 2 by omega)).ne)
      rw [resolutionMean] at e
      have hf : f (z ^ 3) = 1 := by simp [f]
      simp only [Function.comp_def, insertDistances, ht, and_self, true_or, ite_true,
        Bool.false_eq_true, ite_false, hm, hf, constant_length_value] at e
      rcases hv with h0|h2
      · rw [h0] at e
        norm_num at e
      rw [h2] at e
      unfold f at e
      split at e <;> norm_num at e

/-- `lem:calibrate` The resolution laws of pair fidelities identify the mutation fidelity and history. -/
theorem unknown_fidelity (pick : Set (X × X) → X × X) (S : Set X)
    (w v : List (Peel X)) (z q : ℝ)
    (ow : orderedHistory pick S w) (ov : orderedHistory pick S v)
    (hw : w ≠ []) (hv : v ≠ []) (hz : 0 < z) (hz' : z < 1) (hq : 0 < q) (hq' : q < 1)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ f : ℝ → ℝ,
      resolutionMean w (fun d => f (z ^ d x y)) =
      resolutionMean v (fun d => f (q ^ d x y))) :
    z = q ∧ w = v := by
  have eq := le_antisymm (fidelity_le ow hw hz hz' hq hq' h)
    (fidelity_le ov hv hq hq' hz hz' (fun x hx y hy hxy f => (h x hx y hy hxy f).symm))
  subst q
  have all (t : ℝ) : sameSignals S t w v := by
    intro x hx y hy hxy
    let g := Function.invFun (fun n : ℕ => z ^ n)
    have hg (n : ℕ) : g (z ^ n) = n :=
      Function.leftInverse_invFun (pow_right_strictAnti₀ hz hz').injective _
    have e := h x hx y hy hxy (fun a => t ^ g a)
    simpa only [hg, resolution_signal] using e
  exact ⟨rfl,ordered_history_unique pick S w v ow ov (all _) (all _)⟩

end

end IndependentSwitching
