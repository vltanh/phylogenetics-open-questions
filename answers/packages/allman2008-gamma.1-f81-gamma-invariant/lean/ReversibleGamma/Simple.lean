module

public import ReversibleGamma.Multiple

@[expose] public noncomputable section

namespace ReversibleGamma

private theorem some_cross_product {Ω I : Type*} [Fintype Ω] [Fintype I] [Nontrivial I]
    {π w : Ω → ℝ} {f : I → Ω → ℝ} {s b : I → ℝ}
    (hw : w ≠ 0) (norm : ∀ i, weight π (f i) (f i) = 1)
    (sq : ∀ x, w x ^ 2 = 1 + ∑ i, s i * f i x)
    (mult : ∀ i x, w x * f i x = s i * w x + b i * f i x) {i : I} (hsi : s i ≠ 0) :
    ∃ i j, i ≠ j ∧ f i * f j ≠ 0 := by
  by_contra! hp
  have support {k : I} {x : Ω} (hk : s k ≠ 0) (hx : w x ≠ 0) : f k x ≠ 0 := by
    intro h
    have he := mult k x
    rw [h, mul_zero, mul_zero, add_zero] at he
    exact mul_ne_zero hk hx he.symm
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hw
  have unique (k : I) (hki : k ≠ i) : s k = 0 := by
    by_contra hk
    exact mul_ne_zero (support hk hx) (support hsi hx) (congrFun (hp k i hki) x)
  obtain ⟨j, hji⟩ := exists_ne i
  have hj : f j ≠ 0 := by
    intro h
    have hunit := norm j
    simp [h, weight] at hunit
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hj
  have hprod : f j y * f i y = 0 := congrFun (hp j i hji) y
  have hiy := (mul_eq_zero.mp hprod).resolve_left hy
  have hwy : w y = 0 := by
    by_contra h
    exact support hsi h hiy
  have he := sq y
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    (fun k _ hki => mul_eq_zero_of_left (unique k hki) _), hwy, hiy] at he
  norm_num at he

private theorem no_common_nonzero_coefficient {Ω I : Type*} [Fintype Ω] [Nontrivial I]
    {π w : Ω → ℝ} {f : I → Ω → ℝ} {s b : I → ℝ}
    (norm : ∀ i, weight π (f i) (f i) = 1)
    (orth : ∀ i j, i ≠ j → weight π (f i) (f j) = 0)
    (mult : ∀ i x, w x * f i x = s i * w x + b i * f i x)
    {i : I} (hsi : s i ≠ 0) (hbi : b i ≠ 0) (hb : ∀ j, b j = b i) : False := by
  obtain ⟨j, hji⟩ := exists_ne i
  have rel (x : Ω) : b i * (s i * f j x - s j * f i x) = 0 := by
    have hassoc : (s i * w x + b i * f i x) * f j x =
        (s j * w x + b j * f j x) * f i x := by
      rw [← mult, ← mult]
      ring
    rw [add_mul, add_mul, mul_assoc (s i), mul_assoc (s j), mult, mult, hb j] at hassoc
    linear_combination hassoc
  have he : s i * weight π (f j) (f j) - s j * weight π (f i) (f j) = 0 := by
    unfold weight
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro x _
    have hx := (mul_eq_zero.mp (rel x)).resolve_left hbi
    linear_combination (π x * f j x) * hx
  rw [norm j, orth i j hji.symm, mul_one, mul_zero, sub_zero] at he
  exact hsi he

/-- A simple zero-cubic mode and a repeated complementary space.
The differences d, t, u correspond to no middle decay, simple decay and repeated decay.  Paper `lem:simple`. -/
theorem simple_separation {Ω I : Type*} [Fintype Ω] [Fintype I] [Nontrivial I]
    (π w : Ω → ℝ) (f : I → Ω → ℝ) (s b : I → ℝ) (d t u : ℝ)
    (hπ : ∀ x, 0 < π x) (hw : w ≠ 0)
    (norm : ∀ i, weight π (f i) (f i) = 1)
    (orth : ∀ i j, i ≠ j → weight π (f i) (f j) = 0)
    (sq : ∀ x, w x ^ 2 = 1 + ∑ i, s i * f i x)
    (mult : ∀ i x, w x * f i x = s i * w x + b i * f i x)
    (hs : ∃ i, s i ≠ 0)
    (cross : ∀ i j, i ≠ j → u * weight π (f i * f j) (f i * f j) = 0)
    (pair : ∀ i j, d + b i * b j * t + u * weight π (rest w (f i) (b i))
      (rest w (f j) (b j)) = 0) :
    d = 0 ∧ u = 0 ∧ ∃ i j, i ≠ j ∧ f i * f j ≠ 0 := by
  obtain ⟨i, hsi⟩ := hs
  obtain ⟨k, l, hkl, hp⟩ := some_cross_product hw norm sq mult hsi
  have hu := (mul_eq_zero.mp (cross k l hkl)).resolve_right (weight_self_pos hπ hp).ne'
  have residual (a c : I) : d + b a * b c * t = 0 := by simpa [hu] using pair a c
  refine ⟨?_, hu, k, l, hkl, hp⟩
  by_contra hd
  have hbi : b i ≠ 0 := fun h => hd (by simpa [h] using residual i i)
  have ht : t ≠ 0 := fun h => hd (by simpa [h] using residual i i)
  apply no_common_nonzero_coefficient norm orth mult hsi hbi
  intro j
  apply mul_left_cancel₀ hbi
  apply mul_right_cancel₀ ht
  exact add_left_cancel ((residual i j).trans (residual i i).symm)

end ReversibleGamma
