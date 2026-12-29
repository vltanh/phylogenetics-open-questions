module

public import CubeHMM.Envelope

@[expose] public section

namespace CubeHMM

variable {X : Type*} [Fintype X]

theorem single_advance_le (a : Frame X) (p : X → ℝ)
    (hp : ∀ z, 0 ≤ p z) (x y : X) :
    p x * a.move x y * a.emit y ≤ advance a p y := by
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
    (f := fun z => p z * a.move z y)
    (fun z _ => mul_nonneg (hp z) (a.move_nonneg z y)) (Finset.mem_univ x))
    (emit_nonneg a y)

theorem path_mono (r : List (Frame X)) {p q : X → ℝ}
    (h : ∀ z, p z ≤ q z) (x : X) (xs : List X) :
    pathWeight r p x xs ≤ pathWeight r q x xs := by
  induction r generalizing p q x xs with
  | nil => cases xs <;> simp [pathWeight, h]
  | cons a r ih =>
    cases xs with
    | nil => simp [pathWeight]
    | cons y ys =>
      rw [pathWeight, pathWeight]
      exact ih (fun z => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (h x) (a.move_nonneg x z)) (emit_nonneg a z)) y ys

theorem path_le_full (r : List (Frame X)) (p : X → ℝ)
    (hp : ∀ z, 0 ≤ p z) (x : X) (xs : List X) :
    pathWeight r p x xs ≤ full r p := by
  induction r generalizing p x xs with
  | nil =>
    cases xs with
    | nil => exact Finset.single_le_sum (fun z _ => hp z) (Finset.mem_univ x)
    | cons => exact full_nonneg [] p hp
  | cons a r ih =>
    cases xs with
    | nil => exact full_nonneg (a :: r) p hp
    | cons y ys =>
      rw [pathWeight, full]
      exact (path_mono r (single_advance_le a p hp x) y ys).trans
        (ih _ (advance_nonneg a hp) y ys)

theorem path_head (r : List (Frame X)) {p q : X → ℝ} (x : X)
    (h : p x = q x) (xs : List X) :
    pathWeight r p x xs = pathWeight r q x xs := by
  cases r <;> cases xs <;> simp [pathWeight, h]

variable [DecidableEq X]

theorem retained_cons (r : List (Frame X)) (a : Frame X) (p : X → ℝ) :
    retained (a :: r) p = retained r (advance a (restrictMass a.active p)) := by
  simp [retained, estimate, envelope]

theorem retained_le_full (r : List (Frame X)) (p : X → ℝ)
    (hp : ∀ z, 0 ≤ p z) :
    retained r p ≤ full r p := by
  induction r generalizing p with
  | nil => exact le_rfl
  | cons a r ih =>
    have h := ih _ (advance_nonneg a (restriction_nonneg a.active hp))
    have h0 := full_nonneg (a :: r) _ (removed_nonneg a.active hp)
    have cut := full_add (a :: r) (p - restrictMass a.active p) (restrictMass a.active p)
    rw [sub_add_cancel] at cut
    rw [retained_cons, cut]
    exact h.trans (le_add_of_nonneg_left h0)

/-- Any path discarded by the beam costs at most the total omitted likelihood. -/
theorem discarded_path (r : List (Frame X)) (p : X → ℝ)
    (hp : ∀ z, 0 ≤ p z) (x : X) (xs : List X) (h : ¬ survives r x xs) :
    pathWeight r p x xs + retained r p ≤ full r p := by
  induction r generalizing p x xs with
  | nil => cases xs <;> simp [survives, pathWeight, retained, estimate, full] at *
  | cons a r ih =>
    cases xs with
    | nil => simpa [pathWeight] using retained_le_full (a :: r) p hp
    | cons y ys =>
      have cut := full_add (a :: r) (p - restrictMass a.active p) (restrictMass a.active p)
      rw [sub_add_cancel] at cut
      rw [cut, retained_cons]
      have hpos := advance_nonneg a (restriction_nonneg a.active hp)
      by_cases hx : x ∈ a.active
      · have hy : ¬ survives r y ys := fun hy => h ⟨hx, hy⟩
        have h0 := full_nonneg (a :: r) _ (removed_nonneg a.active hp)
        have hpath := single_advance_le a _ (restriction_nonneg a.active hp) x
        have hfirst : restrictMass a.active p x = p x := by simp [restrictMass, hx]
        rw [hfirst] at hpath
        rw [pathWeight]
        exact (add_le_add_left (path_mono r hpath y ys) _).trans
          ((ih _ hpos y ys hy).trans (le_add_of_nonneg_left h0))
      · have hx' : p x = (p - restrictMass a.active p) x := by simp [restrictMass, hx]
        rw [path_head (a :: r) x hx' (y :: ys)]
        exact add_le_add (path_le_full _ _ (removed_nonneg a.active hp) _ _)
          (retained_le_full _ _ hpos)

/-- A retained maximum above the omitted-mass certificate is globally optimal. -/
theorem decode_exact (r : List (Frame X)) (p : X → ℝ)
    (hp : ∀ z, 0 ≤ p z) (x : X) (xs : List X)
    (hs : survives r x xs)
    (hm : ∀ y ys, survives r y ys → pathWeight r p y ys ≤ pathWeight r p x xs)
    (hc : estimate Frame.hi r p - retained r p ≤ pathWeight r p x xs) :
    survives r x xs ∧ ∀ y ys, pathWeight r p y ys ≤ pathWeight r p x xs := by
  refine ⟨hs, ?_⟩
  intro y ys
  by_cases hy : survives r y ys
  · exact hm y ys hy
  · exact (le_sub_iff_add_le.mpr
      ((discarded_path r p hp y ys hy).trans (beam_interval r p hp).2)).trans hc

end CubeHMM
