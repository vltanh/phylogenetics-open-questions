import UnknownThresholds.Main

/-! Solution proofs for the independent theorem interface. -/

namespace UnknownThresholdsChallenge

open UnknownThresholds
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem normalized_edge («λ» : ℝ) (hRatio : 0 < «λ») (s t : Bool) :
    (1 + «λ») * normalizedCost ((«λ» - 1) / («λ» + 1)) s t =
      2 * directedCost «λ» s t := by
  exact UnknownThresholds.normalized_edge «λ» hRatio s t

theorem pendant_optimal_iff {α : Type*} (base : α → ℝ) (parent : α → Bool)
    (x : α) (s : Bool) («λ» : ℝ) (hRatio : 0 < «λ») :
    (∀ y t, base x + directedCost «λ» (parent x) s ≤
      base y + directedCost «λ» (parent y) t) ↔
      (∀ y, base x ≤ base y) ∧ s = parent x := by
  exact UnknownThresholds.pendant_optimal_iff base parent x s «λ» hRatio

theorem normalized_kernel (E : Finset (V × V)) (unknown fixed x : V → Bool) (θ : ℝ) :
    (∑ e ∈ E, normalizedCost θ (fill unknown fixed x e.1) (fill unknown fixed x e.2)) =
      kernelEnergy E unknown fixed θ x := by
  exact UnknownThresholds.normalized_kernel E unknown fixed x θ

theorem kernel_optimal_iff (E : Finset (V × V)) (unknown fixed x : V → Bool)
    («λ» : ℝ) (hRatio : 0 < «λ») :
    KernelOptimal E unknown fixed ((«λ»-1)/(«λ»+1)) x ↔
      OriginalOptimal E unknown fixed «λ» (fill unknown fixed x) := by
  exact UnknownThresholds.kernel_optimal_iff E unknown fixed x «λ» hRatio

theorem original_optimal_lift (E : Finset (V × V)) (unknown fixed x : V → Bool)
    («λ» : ℝ) (hRatio : 0 < «λ») (hx : OriginalOptimal E unknown fixed «λ» x) :
    ∃ y : V → Bool, KernelOptimal E unknown fixed ((«λ»-1)/(«λ»+1)) y ∧
      fill unknown fixed y = x := by
  exact UnknownThresholds.original_optimal_lift E unknown fixed x «λ» hRatio hx

theorem dp_lower (t : CoreTree) (θ : ℝ) (x : Labels t) :
    dp t θ (rootLabel t x) ≤ energy t x θ := by
  exact UnknownThresholds.dp_lower t θ x

theorem dp_attained (t : CoreTree) (θ : ℝ) (s : Bool) :
    ∃ x : Labels t, rootLabel t x = s ∧ energy t x θ = dp t θ s := by
  exact UnknownThresholds.dp_attained t θ s

theorem message_difference (t : CoreTree) (θ : ℝ) :
    dp t θ true - dp t θ false = message t θ := by
  exact UnknownThresholds.message_difference t θ

theorem possible_one_iff (t : CoreTree) (θ : ℝ) :
    Possible t θ true ↔ message t θ ≤ 0 := by
  exact UnknownThresholds.possible_one_iff t θ

theorem possible_zero_iff (t : CoreTree) (θ : ℝ) :
    Possible t θ false ↔ 0 ≤ message t θ := by
  exact UnknownThresholds.possible_zero_iff t θ

theorem state_availability_monotone (t : CoreTree) (ht : Nonnegative t)
    (θ φ : ℝ) (hθφ : θ ≤ φ) :
    (Possible t φ true → Possible t θ true) ∧
      (Possible t θ false → Possible t φ false) := by
  exact UnknownThresholds.state_availability_monotone t ht θ φ hθφ

theorem clipped_message_knots (t : CoreTree) (ht : Nonnegative t) :
    ∃ K : Finset ℝ, AffineOff (fun θ => clamp (message t θ)) K ∧ K.card ≤ 2 * count t := by
  exact UnknownThresholds.clipped_message_knots t ht

theorem marginal_message_knots (a b : ℝ) (n : ℕ) (children : Fin n → CoreTree)
    (hchildren : ∀ i, Nonnegative (children i)) :
    ∃ K : Finset ℝ, AffineOff (message (CoreTree.node a b n children)) K ∧
      K.card ≤ 2 * ∑ i : Fin n, count (children i) := by
  exact UnknownThresholds.marginal_message_knots a b n children hchildren

theorem leave_one_out {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι) (hv : v ∈ s)
    (f : ι → ℝ) (a b θ : ℝ) :
    (a + b*θ + ∑ i ∈ s, f i) - f v = a + b*θ + ∑ i ∈ s.erase v, f i := by
  exact UnknownThresholds.leave_one_out s v hv f a b θ

theorem component_work_bound (m e : ℕ) (he : e ≤ m) :
    componentWork m e ≤ 26 * m * m + 8 * m := by
  exact UnknownThresholds.component_work_bound m e he

end UnknownThresholdsChallenge
