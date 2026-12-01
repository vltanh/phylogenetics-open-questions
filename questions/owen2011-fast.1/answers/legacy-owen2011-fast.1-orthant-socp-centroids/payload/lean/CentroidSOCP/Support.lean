import CentroidSOCP.Schedule

noncomputable section
open scoped BigOperators

namespace CentroidSOCP

theorem weighted_block_sum {I H : Type*} [Fintype I] [Fintype H]
    [DecidableEq H] (block : I → Option H) (coefficient : H → ℝ) (mass : I → ℝ) :
    (∑ i, (block i).elim 0 (fun h => coefficient h * mass i)) =
      ∑ h, coefficient h * ∑ i, if block i = some h then mass i else 0 := by
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  cases block i <;> simp

section Support
variable {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
variable {C : Axis K I J → Axis K I J → Prop}
variable {c d : K → ℝ} {a : I → ℝ} {b : J → ℝ}

/-- Converting a proper support to conic variables preserves its exact squared
path cost. The ratio inequality is precisely the consequence of P1 and P2
needed on each incompatible pair. This theorem does not assert that a given
support is geodesic. -/
theorem proper_support_cone {H : Type*} [Fintype H] [DecidableEq H]
    (left : I → Option H) (right : J → Option H) (A B : H → ℝ)
    (hA : ∀ h, 0 < A h) (hB : ∀ h, 0 < B h)
    (hleft : ∀ h, (∑ i, if left i = some h then a i ^ 2 else 0) = A h ^ 2)
    (hright : ∀ h, (∑ j, if right j = some h then b j ^ 2 else 0) = B h ^ 2)
    (hratio : ∀ i j, ¬ C (.inr (.inl i)) (.inr (.inr j)) → a i * b j ≠ 0 →
      ∃ h g, left i = some h ∧ right j = some g ∧ A h * B g ≤ A g * B h) :
    ConeFeasible C a b
      (fun i => (left i).elim 0 (fun h => B h / A h * a i ^ 2))
      (fun j => (right j).elim 0 (fun h => A h / B h * b j ^ 2)) ∧
    coneValue c d a b
      (fun i => (left i).elim 0 (fun h => B h / A h * a i ^ 2))
      (fun j => (right j).elim 0 (fun h => A h / B h * b j ^ 2)) =
        baseline c d a b + 2 * ∑ h, A h * B h := by
  have hv (i : I) : 0 ≤ (left i).elim 0 (fun h => B h / A h * a i ^ 2) := by
    cases left i with
    | none => exact le_rfl
    | some h => exact mul_nonneg (div_nonneg (hB h).le (hA h).le) (sq_nonneg _)
  have hw (j : J) : 0 ≤ (right j).elim 0 (fun h => A h / B h * b j ^ 2) := by
    cases right j with
    | none => exact le_rfl
    | some h => exact mul_nonneg (div_nonneg (hA h).le (hB h).le) (sq_nonneg _)
  constructor
  · refine ⟨hv, hw, ?_⟩
    intro i j hij
    by_cases hz : a i * b j = 0
    · simpa [hz] using mul_nonneg (hv i) (hw j)
    · obtain ⟨h, g, hli, hrj, horder⟩ := hratio i j hij hz
      have hc : 1 ≤ (B h / A h) * (A g / B g) := by
        rw [div_mul_div_comm]
        apply (le_div_iff₀ (mul_pos (hA _) (hB _))).2
        nlinarith
      simp only [hli, hrj, Option.elim_some]
      calc
        (a i * b j) ^ 2 = 1 * (a i * b j) ^ 2 := by ring
        _ ≤ ((B h / A h) * (A g / B g)) *
            (a i * b j) ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
        _ = _ := by ring
  · have hl : (∑ i, (left i).elim 0 (fun h => B h / A h * a i ^ 2)) =
        ∑ h, A h * B h := by
      rw [weighted_block_sum]
      simp_rw [hleft]
      apply Finset.sum_congr rfl
      intro h _
      field_simp [ne_of_gt (hA h)]
      <;> ring
    have hr : (∑ j, (right j).elim 0 (fun h => A h / B h * b j ^ 2)) =
        ∑ h, A h * B h := by
      rw [weighted_block_sum]
      simp_rw [hright]
      apply Finset.sum_congr rfl
      intro h _
      field_simp [ne_of_gt (hB h)]
      <;> ring
    unfold coneValue
    rw [hl, hr]
    ring

/-- A zero candidate coordinate never needs positive conic overhead. This
normalization makes the boundary cases explicit. -/
theorem trim_zero_rows {v : I → ℝ} {w : J → ℝ} (h : ConeFeasible C a b v w) :
    ConeFeasible C a b (fun i => if a i = 0 then 0 else v i) w ∧
    coneValue c d a b (fun i => if a i = 0 then 0 else v i) w ≤
      coneValue c d a b v w := by
  classical
  constructor
  · refine ⟨?_, h.w_nonneg, ?_⟩
    · intro i
      split_ifs <;> simp_all [h.v_nonneg i]
    · intro i j hij
      by_cases hz : a i = 0
      · simp [hz]
      · simpa [hz] using h.product i j hij
  · unfold coneValue
    apply add_le_add_left
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro i _
    by_cases hz : a i = 0
    · simpa [hz] using h.v_nonneg i
    · simp [hz]

/-- Exact epigraph equivalence once a classical geodesic support witness is
supplied. The only distance equality hypothesis is the published support-path
formula; the novel conic-to-metric direction is proved by the explicit path. -/
theorem epigraph_from_geodesic_support {H : Type*} [Fintype H] [DecidableEq H]
    (hsym : Symmetric C)
    (hc : ∀ k, 0 ≤ c k) (hd : ∀ k, 0 ≤ d k)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 < b j)
    (hleftEnv : Admissible C (start (J := J) (c + d) (fun _ => 1)))
    (hrightEnv : Admissible C (finish (I := I) (c + d) (fun _ => 1)))
    (hx : Admissible C (start (J := J) c a))
    (hy : Admissible C (finish (I := I) d b))
    (left : I → Option H) (right : J → Option H) (A B : H → ℝ)
    (hA : ∀ h, 0 < A h) (hB : ∀ h, 0 < B h)
    (hleft : ∀ h, (∑ i, if left i = some h then a i ^ 2 else 0) = A h ^ 2)
    (hright : ∀ h, (∑ j, if right j = some h then b j ^ 2 else 0) = B h ^ 2)
    (hratio : ∀ i j, ¬ C (.inr (.inl i)) (.inr (.inr j)) → a i * b j ≠ 0 →
      ∃ h g, left i = some h ∧ right j = some g ∧ A h * B g ≤ A g * B h)
    (hgeodesic : intrinsicDistance C (start c a) (finish d b) ^ 2 =
      baseline c d a b + 2 * ∑ h, A h * B h) (r : ℝ) :
    (∃ v : I → ℝ, ∃ w : J → ℝ,
      ConeFeasible C a b v w ∧ coneValue c d a b v w ≤ r) ↔
        intrinsicDistance C (start c a) (finish d b) ^ 2 ≤ r := by
  constructor
  · rintro ⟨v, w, hcone, hr⟩
    exact (cone_upper_bound hsym hc hd ha hb hleftEnv hrightEnv hx hy hcone).trans hr
  · intro hr
    obtain ⟨hcone, hvalue⟩ := proper_support_cone (c := c) (d := d)
      left right A B hA hB hleft hright hratio
    refine ⟨_, _, hcone, ?_⟩
    rw [hvalue, ← hgeodesic]
    exact hr

end Support
end CentroidSOCP
