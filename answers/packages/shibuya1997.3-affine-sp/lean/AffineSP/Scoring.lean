module

public import AffineSP.Shape

public section

open scoped BigOperators

namespace AffineSP

private theorem foldl_offset {d : ℕ} (masks : List (Col d)) (x : Coord d) (i : Fin d) :
    masks.foldl advance x i = x i + endAt masks i := by
  induction masks generalizing x with
  | nil => simp [endAt]
  | cons mask rest ih =>
    rw [List.foldl_cons, ih]
    show _ = _ + rest.foldl advance (advance (fun _ => 0) mask) i
    rw [ih]
    simp [advance, Nat.add_assoc]

theorem endAt_cons {d : ℕ} (mask : Col d) (rest : List (Col d)) (i : Fin d) :
    endAt (mask :: rest) i = (if i ∈ mask then 1 else 0) + endAt rest i := by
  show rest.foldl advance (advance (fun _ => 0) mask) i = _
  rw [foldl_offset]
  simp [advance]

private theorem pair_score_step {d : ℕ} {α : Type} (s : Fin d → List α)
    (c : Costs α) (t : ℚ) (i j : Fin d) (x r : Coord d) (mask : Col d) (rest : List (Col d))
    (h : ∀ i, x i + endAt (mask :: rest) i ≤ (s i).length) :
    projectedCost c t (orientation (r i) (r j)) (projected s i j x (mask :: rest)) =
      symbolCost c t (orientation (r i) (r j)) (pairAt s i j x mask) +
        projectedCost c t (orientation (appendShape r mask i) (appendShape r mask j))
          (projected s i j (advance x mask) rest) := by
  have hget (k : Fin d) (hk : k ∈ mask) : x k < (s k).length := by
    have hb := h k
    rw [endAt_cons, ite_eq_left hk] at hb
    omega
  rw [step_orientation]
  by_cases hi : i ∈ mask <;> by_cases hj : j ∈ mask
  · simp [projected, pairAt, hi, hj, List.getElem?_eq_getElem (hget i hi),
      List.getElem?_eq_getElem (hget j hj), projectedCost, pairDirection]
  · simp [projected, pairAt, hi, hj, List.getElem?_eq_getElem (hget i hi),
      projectedCost, pairDirection]
  · simp [projected, pairAt, hi, hj, List.getElem?_eq_getElem (hget j hj),
      projectedCost, pairDirection]
  · simp [projected, pairAt, hi, hj, symbolCost]

private theorem projection_aux {d : ℕ} {α : Type} (s : Fin d → List α)
    (w : Fin d → Fin d → ℚ) (c : Costs α) (t : ℚ) (masks : List (Col d)) (x r : Coord d)
    (h : ∀ i, x i + endAt masks i ≤ (s i).length) :
    (∑ i : Fin d, ∑ j : Fin d, if i < j then
        w i j * projectedCost c t (orientation (r i) (r j)) (projected s i j x masks) else 0) =
      liftedScore s w c t x r masks := by
  induction masks generalizing x r with
  | nil => simp [projected, projectedCost, liftedScore]
  | cons mask rest ih =>
    have hr (i : Fin d) : advance x mask i + endAt rest i ≤ (s i).length := by
      rw [advance, Nat.add_assoc, ← endAt_cons]
      exact h i
    rw [liftedScore, ← ih (advance x mask) (appendShape r mask) hr]
    unfold stepCost
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j
    · simp only [hij, ite_true, pair_score_step s c t i j x r mask rest h, mul_add]
    · simp [hij]

theorem projection_equals_lift {d : ℕ} {α : Type} (s : Fin d → List α)
    (w : Fin d → Fin d → ℚ) (c : Costs α) (t : ℚ) (masks : List (Col d)) (h : legal s masks) :
    score s w c t masks = liftedScore s w c t (fun _ => 0) (fun _ => 0) masks := by
  have hr (i : Fin d) : 0 + endAt masks i ≤ (s i).length := by simp [h.2 i]
  simpa [score, orientation] using projection_aux s w c t masks (fun _ => 0) (fun _ => 0) hr

private def IsAffine (f : ℚ → ℚ) : Prop := ∃ a b : ℚ, ∀ t, f t = a + b * t

private theorem affine_const (c : ℚ) : IsAffine (fun _ => c) :=
  ⟨c, 0, by simp⟩

private theorem affine_add {f g : ℚ → ℚ} (hf : IsAffine f) (hg : IsAffine g) :
    IsAffine (fun t => f t + g t) := by
  obtain ⟨a, b, ha⟩ := hf
  obtain ⟨c, d, hc⟩ := hg
  refine ⟨a+c, b+d, fun t => ?_⟩
  change f t + g t = _
  rw [ha, hc]
  ring

private theorem affine_scale {f : ℚ → ℚ} (c : ℚ) (hf : IsAffine f) :
    IsAffine (fun t => c * f t) := by
  obtain ⟨a, b, ha⟩ := hf
  refine ⟨c*a, c*b, fun t => ?_⟩
  change c * f t = _
  rw [ha]
  ring

private theorem affine_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ → ℚ)
    (hf : ∀ i ∈ s, IsAffine (f i)) : IsAffine (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using affine_const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact affine_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem affine_symbol {α : Type} (c : Costs α) (hc : c.affine)
    (prev : Orientation) (pair : PairColumn α) : IsAffine (fun t => symbolCost c t prev pair) := by
  rcases pair with ⟨a,b⟩
  cases a <;> cases b
  · exact affine_const 0
  · apply affine_add hc.2.1
    by_cases h : prev = pairDirection (none, some ‹α›)
    · simpa only [h, ite_true] using affine_const 0
    · simpa only [h, ite_false, IsAffine] using hc.1
  · apply affine_add hc.2.1
    by_cases h : prev = pairDirection (some ‹α›, none)
    · simpa only [h, ite_true] using affine_const 0
    · simpa only [h, ite_false, IsAffine] using hc.1
  · exact hc.2.2 _ _

private theorem affine_step {d : ℕ} {α : Type} (s : Fin d → List α)
    (w : Fin d → Fin d → ℚ) (c : Costs α) (hc : c.affine) (x r : Coord d) (mask : Col d) :
    IsAffine (fun t => stepCost s w c t x r mask) := by
  unfold stepCost
  apply affine_sum
  intro i _
  apply affine_sum
  intro j _
  by_cases hij : i < j
  · simpa only [hij, ite_true] using affine_scale (w i j)
      (affine_symbol c hc (orientation (r i) (r j)) (pairAt s i j x mask))
  · simpa only [hij, ite_false] using affine_const 0

theorem lifted_score_affine {d : ℕ} {α : Type} (s : Fin d → List α)
    (w : Fin d → Fin d → ℚ) (c : Costs α) (hc : c.affine) (masks : List (Col d)) :
    ∃ a b : ℚ, ∀ t, liftedScore s w c t (fun _ => 0) (fun _ => 0) masks = a + b * t := by
  have h (x r : Coord d) : IsAffine (fun t => liftedScore s w c t x r masks) := by
    induction masks generalizing x r with
    | nil => exact affine_const 0
    | cons mask rest ih =>
      exact affine_add (affine_step s w c hc x r mask) (ih (advance x mask) (appendShape r mask))
  exact h _ _

end AffineSP
