module

public import ReversibleGamma.Common
public import ReversibleGamma.Table

@[expose] public noncomputable section

namespace ReversibleGamma

/-- The ratio of the row factors gives the spacing multiplier in each model. -/
private theorem scaled_grid {I X : Type*} (r s : Rates) (v w : I → ℝ) (d e : X → ℝ)
    (obs : ∀ i x, survival r.p r.shape (v i * d x) = survival s.p s.shape (w i * e x))
    {i j : I} {x y z : X}
    (hi : 0 < v i) (hij : v i < v j) (hi' : 0 < w i) (hij' : w i < w j)
    (hx : 0 < d x) (hxy : d x < d y) (hyz : d y < d z)
    (hx' : 0 < e x) (hxy' : e x < e y) (hyz' : e y < e z) : r = s := by
  have row (t : X) : ratePair r (v j / v i) (v i * d t) =
      ratePair s (w j / w i) (w i * e t) := by
    unfold ratePair
    rw [← mul_assoc, div_mul_cancel₀ _ hi.ne', ← mul_assoc, div_mul_cancel₀ _ hi'.ne']
    exact Prod.ext (obs i t) (obs j t)
  exact grid_rates r s (mul_pos hi hx) (mul_lt_mul_of_pos_left hxy hi)
    (mul_lt_mul_of_pos_left hyz hi) (mul_pos hi' hx') (mul_lt_mul_of_pos_left hxy' hi')
    (mul_lt_mul_of_pos_left hyz' hi') ((one_lt_div hi).mpr hij) ((one_lt_div hi').mpr hij')
    (row x) (row y) (row z)

/-- The pairwise recovery criterion on arbitrary collections of pairs. The spectrum
and distances of the second representation may have unknown multiplicities.  Paper `prop:pair`. -/
theorem pair_grid_identification {Ω I J X : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I] [Fintype J]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (V : J → Ω → ℝ) (v : I → ℝ) (w : J → ℝ)
    (r s : Rates) (d e : X → ℝ) (hd : ∀ x, 0 < d x) (he : ∀ x, 0 < e x)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ j, 0 ≤ w j)
    (hu : Modes π U) (hz : Modes π V)
    (nv : meanDiagonal π (action π U v) = 1) (nw : meanDiagonal π (action π V w) = 1)
    (rich : ((∃ i j, 0 < v i ∧ v i < v j) ∧ (∃ x y z, d x < d y ∧ d y < d z)) ∨
      ((∃ i j k, 0 < v i ∧ v i < v j ∧ v j < v k) ∧ (∃ x y, d x < d y)))
    (obs : ∀ x, pairTransition π U v r (d x) = pairTransition π V w s (e x)) :
    r = s ∧ action π U v = action π V w ∧ d = e := by
  obtain ⟨x₀, i₀, hi₀⟩ : ∃ _ : X, ∃ i, 0 < v i := by
    rcases rich with ⟨⟨i, _, hi, _⟩, ⟨x, _⟩⟩ | ⟨⟨i, _, _, hi, _⟩, ⟨x, _⟩⟩ <;>
      exact ⟨x, i, hi⟩
  obtain ⟨m, hm, _, order, act, eig⟩ :=
    common_modes π U V v w r s _ _ (hd x₀) (he x₀) hv hw hu hz (obs x₀)
  have hm0 (i : I) : 0 ≤ m i := by
    obtain ⟨j, hj⟩ := hm i
    rw [hj]
    exact hw j
  have hpos (i : I) (hi : 0 < v i) : 0 < m i := by
    apply ((pair_decreasing s (he x₀)).lt_iff_gt (hm0 i) le_rfl).mp
    rw [← eig i]
    simpa [survival] using pair_decreasing r (hd x₀) le_rfl hi.le hi
  have pair (x : X) (i : I) :
      survival r.p r.shape (d x * v i) = survival s.p s.shape (e x * m i) := by
    have h := obs x
    unfold pairTransition at h
    have hs := act (fun t => survival s.p s.shape (e x * t))
    exact mode_overlap _ _ _ _ _ hu hu (h.trans hs.symm) i i (by rw [hu.unit]; exact one_ne_zero)
  have swap (i : I) (x : X) :
      survival r.p r.shape (v i * d x) = survival s.p s.shape (m i * e x) := by
    rw [mul_comm, mul_comm (m i), pair]
  have dist (x y : X) : d x < d y ↔ e x < e y := by
    have h := (pair_decreasing r hi₀).lt_iff_gt (hd y).le (hd x).le
    rw [swap i₀ y, swap i₀ x] at h
    exact h.symm.trans ((pair_decreasing s (hpos i₀ hi₀)).lt_iff_gt (he y).le (he x).le)
  have rates : r = s := by
    rcases rich with ⟨⟨i, j, hi, hij⟩, ⟨x, y, z, hxy, hyz⟩⟩ |
        ⟨⟨i, j, k, hi, hij, hjk⟩, ⟨x, y, hxy⟩⟩
    · exact scaled_grid r s v m d e swap hi hij (hpos i hi) ((order i j).mp hij)
        (hd x) hxy hyz (he x) ((dist x y).mp hxy) ((dist y z).mp hyz)
    · exact scaled_grid r s d e v m pair (hd x) hxy (he x) ((dist x y).mp hxy)
        hi hij hjk (hpos i hi) ((order i j).mp hij) ((order j k).mp hjk)
  subst s
  have invert (x : X) := pair_identification π U V v w r _ _ (hd x) (he x)
    hv hw hu hz nv nw (obs x)
  exact ⟨rfl, (invert x₀).2, funext fun x => (invert x).1⟩

/-- A single same-state probability suffices for an extra pair. The witness is
a nonconstant mode that does not vanish at the chosen state.  Paper `lem:scalar`. -/
theorem same_state_distance {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (v : I → ℝ) (r : Rates) (a : Ω) (d e : ℝ)
    (ha : 0 < π a) (hv : ∀ i, 0 ≤ v i) (hd : 0 ≤ d) (he : 0 ≤ e)
    (witness : ∃ i, 0 < v i ∧ U i a ≠ 0)
    (obs : π a * pairTransition π U v r d (fun x => if x = a then 1 else 0) a =
      π a * pairTransition π U v r e (fun x => if x = a then 1 else 0) a) :
    d = e := by
  have entry (t : ℝ) :
      π a * pairTransition π U v r t (fun x => if x = a then 1 else 0) a =
        π a ^ 2 * ∑ i, U i a ^ 2 * survival r.p r.shape (v i * t) := by
    unfold pairTransition action
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [weight, mul_ite, mul_comm t]
    ring
  have dec : StrictAntiOn (fun t => ∑ i, U i a ^ 2 * survival r.p r.shape (v i * t))
      (Set.Ici 0) := by
    intro x hx y hy hxy
    refine Finset.sum_lt_sum ?_ ?_
    · intro i _
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rcases (hv i).eq_or_lt with hi | hi
      · simp [← hi]
      · exact (pair_decreasing r hi hx hy hxy).le
    · obtain ⟨i, hi, hn⟩ := witness
      exact ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (pair_decreasing r hi hx hy hxy)
        (sq_pos_of_ne_zero hn)⟩
  rw [entry, entry] at obs
  exact dec.injOn hd he (mul_left_cancel₀ (sq_pos_of_ne_zero ha.ne').ne' obs)

/-- Completeness and a constant zero space supply the nonvanishing term.  Paper `lem:scalar`. -/
theorem same_state_witness {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [Nontrivial Ω]
    [Fintype I] {π : Ω → ℝ} {U : I → Ω → ℝ} {v : I → ℝ} (a : Ω)
    (hu : Modes π U) (hv : ∀ i, 0 ≤ v i) (hz : ∀ i, v i = 0 → ∀ x y, U i x = U i y) :
    ∃ i, 0 < v i ∧ U i a ≠ 0 := by
  by_contra! h
  obtain ⟨b, hb⟩ := exists_ne a
  let f (x : Ω) : ℝ := if x = a then 1 else 0
  have eq : f a = f b := by
    rw [← hu.expand f a, ← hu.expand f b]
    apply Finset.sum_congr rfl
    intro i _
    rcases (hv i).eq_or_lt with hi | hi
    · rw [hz i hi.symm a b]
    · simp [weight, f, mul_ite, h i hi]
  simp [f, hb] at eq

end ReversibleGamma
