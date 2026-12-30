module

public import StrandFibres.Defs

@[expose] public section

namespace StrandFibres

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

theorem sum_perm (σ : Equiv.Perm ι) (f : ι → ℝ) :
    (∑ i, f (σ i)) = ∑ i, f i :=
  Fintype.sum_equiv σ _ _ (fun _ => rfl)

theorem sum_swap (σ : Equiv.Perm ι) (hσ : Function.Involutive σ)
    (f g : ι → ℝ) :
    (∑ i, f i * g (σ i)) = ∑ i, f (σ i) * g i := by
  calc
    (∑ i, f i * g (σ i)) = ∑ i, f (σ i) * g (σ (σ i)) :=
      (sum_perm σ (fun i => f i * g (σ i))).symm
    _ = ∑ i, f (σ i) * g i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hσ i]

theorem sum_linMix_swap (σ : Equiv.Perm ι) (hσ : Function.Involutive σ)
    (a b : ℝ) (f g : ι → ℝ) :
    (∑ i, f i * linMix σ a b g i) = ∑ i, linMix σ a b f i * g i := by
  simp only [linMix, mul_add, add_mul]
  simp only [Finset.sum_add_distrib]
  have hcross := sum_swap σ hσ f g
  calc
    (∑ i, f i * (a * g i)) + (∑ i, f i * (b * g (σ i))) =
        a * (∑ i, f i * g i) + b * (∑ i, f i * g (σ i)) := by
      simp only [Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
    _ = a * (∑ i, f i * g i) + b * (∑ i, f (σ i) * g i) := by rw [hcross]
    _ = (∑ i, (a * f i) * g i) + (∑ i, (b * f (σ i)) * g i) := by
      simp only [Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

omit [Fintype ι] in
theorem linMix_zero (σ : Equiv.Perm ι) (hσ : Function.Involutive σ)
    (a b : ℝ) (hdet : a ^ 2 - b ^ 2 ≠ 0) (f : ι → ℝ)
    (hzero : ∀ i, linMix σ a b f i = 0) : ∀ i, f i = 0 := by
  intro i
  have hi := hzero i
  have hj := hzero (σ i)
  simp only [linMix, hσ i] at hi hj
  have hprod : (a ^ 2 - b ^ 2) * f i = 0 := by
    linear_combination a * hi - b * hj
  exact (mul_eq_zero.mp hprod).resolve_left hdet

theorem rowScale_independent {A : Table ι} (hA : RowIndependent A)
    (w : ι → ℝ) (hw : ∀ i, w i ≠ 0) : RowIndependent (rowScale w A) := by
  intro v hv
  have hcoef : ∀ i, v i * w i = 0 := hA (fun i => v i * w i) (by
    intro j
    simpa only [rowScale, mul_assoc] using hv j)
  intro i
  exact (mul_eq_zero.mp (hcoef i)).resolve_right (hw i)

theorem mixedRows_independent (σ : Equiv.Perm ι) (hσ : Function.Involutive σ)
    (a b : ℝ) (hdet : a ^ 2 - b ^ 2 ≠ 0)
    {A : Table ι} (hA : RowIndependent A) :
    RowIndependent (mixedRows σ a b A) := by
  intro v hv
  have hcoef : ∀ i, linMix σ a b v i = 0 := hA (linMix σ a b v) (by
    intro j
    rw [← sum_linMix_swap σ hσ a b v (fun i => A i j)]
    exact hv j)
  exact linMix_zero σ hσ a b hdet v hcoef

theorem mixing_adjoint_inverse (σ : Equiv.Perm ι) (hσ : Function.Involutive σ)
    (t : ℝ) (hd : 1 - 2 * t ≠ 0) (f g : ι → ℝ) :
    (∑ i, unmix σ t f i * mix σ t g i) = ∑ i, f i * g i := by
  have hp : ∀ i,
      unmix σ t f i * mix σ t g i +
        unmix σ t f (σ i) * mix σ t g (σ i) =
      f i * g i + f (σ i) * g (σ i) := by
    intro i
    calc
      _ = (f i * g i + f (σ i) * g (σ i)) * ((1 - 2 * t) * (1 - 2 * t)⁻¹) := by
        simp only [unmix, numerator, mix, linMix, hσ i, div_eq_mul_inv]
        ring
      _ = _ := by rw [mul_inv_cancel₀ hd, mul_one]
  have hs := congrArg (fun q : ι → ℝ => ∑ i, q i) (funext hp)
  simp only [Finset.sum_add_distrib] at hs
  rw [sum_perm σ (fun i => unmix σ t f i * mix σ t g i),
    sum_perm σ (fun i => f i * g i)] at hs
  linarith

theorem unmix_sum (σ : Equiv.Perm ι) (t : ℝ) (hd : 1 - 2 * t ≠ 0)
    (p : ι → ℝ) (hp : ∑ i, p i = 1) : ∑ i, unmix σ t p i = 1 := by
  simp only [unmix, numerator, linMix]
  rw [← Finset.sum_div]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_perm, hp]
  convert div_self hd using 1; ring

omit [Fintype ι] in
theorem perturb_weight (σ : Equiv.Perm ι) (t : ℝ) (M : Model ι)
    (hd : 1 - 2 * t ≠ 0)
    (hn : ∀ i, numerator σ t M.root i ≠ 0) (i j : ι) :
    (perturb σ t M).root i * (perturb σ t M).right i j =
      unmix σ t (fun r => M.root r * M.right r j) i := by
  dsimp [perturb, unmix]
  field_simp [hn i, hd]


/-- `thm:identity` Inverse mixing preserves every joint probability. -/
theorem observation_invariant (σ : Equiv.Perm ι) (hσ : Function.Involutive σ)
    (t : ℝ) (M : Model ι) (hd : 1 - 2 * t ≠ 0)
    (hn : ∀ i, numerator σ t M.root i ≠ 0) :
    ∀ j k, observation (perturb σ t M) j k = observation M j k := by
  intro j k
  calc
    observation (perturb σ t M) j k =
        ∑ i, ((perturb σ t M).root i * (perturb σ t M).right i k) *
          mix σ t (fun r => M.left r j) i := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [perturb]
      ring
    _ = ∑ i, unmix σ t (fun r => M.root r * M.right r k) i *
        mix σ t (fun r => M.left r j) i := by
      simp only [perturb_weight σ t M hd hn]
    _ = ∑ i, (M.root i * M.right i k) * M.left i j :=
      mixing_adjoint_inverse σ hσ t hd _ _
    _ = observation M j k := by
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- `thm:channels` Fixed descendant channels preserve indistinguishability. -/
theorem extended_observation_invariant {α β : Type*}
    (σ : Equiv.Perm ι) (hσ : Function.Involutive σ)
    (t : ℝ) (M : Model ι) (hd : 1 - 2 * t ≠ 0)
    (hn : ∀ i, numerator σ t M.root i ≠ 0)
    (K : ι → α → ℝ) (L : ι → β → ℝ) :
    ∀ x y, extendedObservation (perturb σ t M) K L x y =
      extendedObservation M K L x y := by
  intro x y
  simp only [extendedObservation, observation_invariant σ hσ t M hd hn]

theorem weighted_fraction_symmetry (t x y x' y' a b : ℝ)
    (hxy : x * y' = y * x')
    (hx : (1 - t) * x - t * y ≠ 0)
    (hx' : (1 - t) * x' - t * y' ≠ 0) :
    ((1 - t) * (x * a) - t * (y * b)) / ((1 - t) * x - t * y) =
    ((1 - t) * (x' * a) - t * (y' * b)) / ((1 - t) * x' - t * y') := by
  apply (div_eq_div_iff hx hx').2
  have hh := congrArg (fun z : ℝ => t * (1 - t) * (a - b) * z) hxy
  nlinarith only [hh]

omit [Fintype ι] in
theorem perturb_right_symmetric (c σ : Equiv.Perm ι)
    (hcomm : ∀ i, σ (c i) = c (σ i)) (t : ℝ) (M : Model ι)
    (hB : SymmetricUnder c M.right) (hcompat : RatioCompatible c σ M.root)
    (hn : ∀ i, numerator σ t M.root i ≠ 0) :
    SymmetricUnder c (perturb σ t M).right := by
  intro i j
  dsimp [perturb, numerator, linMix]
  rw [hcomm i, hB i j, hB (σ i) j]
  simp only [neg_mul]
  symm
  apply weighted_fraction_symmetry
  · exact hcompat i
  · simpa only [numerator, linMix, neg_mul, sub_eq_add_neg] using hn i
  · simpa only [numerator, linMix, neg_mul, sub_eq_add_neg, hcomm i] using hn (c i)

omit [Fintype ι] in
theorem mix_relative (σ : Equiv.Perm ι) (hσ : Function.Involutive σ)
    (s t : ℝ) (hs : 1 - 2 * s ≠ 0) (f : ι → ℝ) (i : ι) :
    mix σ t f i = mix σ ((t - s) / (1 - 2 * s)) (mix σ s f) i := by
  simp only [mix, linMix, hσ i]
  have hdiv : (t - s) / (1 - 2 * s) * (1 - 2 * s) = t - s :=
    div_mul_cancel₀ _ hs
  linear_combination (f i - f (σ i)) * hdiv

/-- A nontrivial mixture of two independent rows cannot be any original row. -/
theorem mixed_row_not_original [DecidableEq ι]
    (σ : Equiv.Perm ι) {A : Table ι} (hA : RowIndependent A)
    (i : ι) (hi : σ i ≠ i) (t : ℝ) (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    ∀ k, ¬ (∀ j, mix σ t (fun r => A r j) i = A k j) := by
  intro k hk
  let v : ι → ℝ := fun r =>
    (if r = i then 1 - t else 0) + (if r = σ i then t else 0) -
      (if r = k then 1 else 0)
  have hv : ∀ j, ∑ r, v r * A r j = 0 := by
    intro j
    have hj := hk j
    dsimp [mix, linMix] at hj
    simpa [v, add_mul, sub_mul, ite_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib] using sub_eq_zero.mpr hj
  have hz := hA v hv
  by_cases hkσ : k = σ i
  · have h := hz i
    have hiσ : i ≠ σ i := Ne.symm hi
    simp [v, hkσ, hiσ] at h
    exact ht1 (by linarith)
  · have h := hz (σ i)
    have hσk : σ i ≠ k := Ne.symm hkσ
    simp [v, hi, hσk] at h
    exact ht0 h


/-- `thm:distinct` Distinct parameters cannot agree after a hidden row permutation. -/
theorem perturb_not_relabelled (σ : Equiv.Perm ι)
    (hσ : Function.Involutive σ) (hmoved : ∃ i, σ i ≠ i)
    (M : Model ι) (hA : RowIndependent M.left)
    (s t : ℝ) (hs : s < 1 / 4) (ht : t < 1 / 4) (hne : s ≠ t) :
    ¬ Relabelled (perturb σ t M) (perturb σ s M) := by
  classical
  have hds : 1 - 2 * s ≠ 0 := by linarith
  have hdet : (1 - s) ^ 2 - s ^ 2 ≠ 0 := by
    nlinarith
  have hAs : RowIndependent (perturb σ s M).left :=
    mixedRows_independent σ hσ (1 - s) s hdet hA
  let u : ℝ := (t - s) / (1 - 2 * s)
  have hu0 : u ≠ 0 := by
    dsimp [u]
    apply div_ne_zero
    · exact sub_ne_zero.mpr (Ne.symm hne)
    · exact hds
  have hu1 : u ≠ 1 := by
    intro hu
    have he : t - s = 1 - 2 * s := (div_eq_one_iff_eq hds).mp hu
    linarith
  rintro ⟨ρ, _, hrows, _⟩
  rcases hmoved with ⟨i, hi⟩
  apply mixed_row_not_original σ hAs i hi u hu0 hu1 (ρ i)
  intro j
  change mix σ ((t - s) / (1 - 2 * s)) (mix σ s (fun r => M.left r j)) i = _
  rw [← mix_relative σ hσ s t hds (fun r => M.left r j) i]
  exact hrows i j

end StrandFibres
