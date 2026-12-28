import IndependentSwitching.HalfRates

/-!
Conjugacy closure for all interior switching rates. Equal transition rows
identify the fair-coordinate fibres. An arbitrary state relabelling descends
to a relabelling of the non-half kernel, while fibre cardinalities identify
the number of half-rate coordinates. Source-reviewed draft; not compiled.
-/

noncomputable section
namespace IndependentSwitching

universe u v w z

theorem same_transition_row_relabels {S : Type u} {T : Type v}
    (P : S → S → ℝ) (Q : T → T → ℝ) (e : S ≃ T)
    (he : ∀ x y, P x y = Q (e x) (e y)) (x y : S) :
    sameTransitionRow P x y ↔ sameTransitionRow Q (e x) (e y) := by
  constructor
  · intro h z
    simpa only [he, Equiv.apply_symm_apply] using h (e.symm z)
  · intro h z
    calc
      P x z = Q (e x) (e z) := he x z
      _ = Q (e y) (e z) := h (e z)
      _ = P y z := (he y z).symm

section AllInterior

variable {I : Type u} {J : Type v} {I' : Type w} {J' : Type z}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype I'] [DecidableEq I'] [Fintype J'] [DecidableEq J']

/-- Every interior switching rate is identified with multiplicity from the
unlabelled transition matrix. The non-half rates match through a coordinate
bijection, and the numbers of half-rate coordinates are equal. No coordinate
wiring within the indistinguishable fair fibres is asserted. -/
theorem all_interior_rates_identifiable (p : I → ℝ) (q : I' → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (hq : ∀ i, 0 < q i ∧ q i < 1)
    (hph : ∀ i, p i ≠ 1 / 2) (hqh : ∀ i, q i ≠ 1 / 2)
    (e : ((I → Bool) × (J → Bool)) ≃ ((I' → Bool) × (J' → Bool)))
    (he : ∀ x y, halfKernel p x y = halfKernel q (e x) (e y)) :
    (Fintype.card J = Fintype.card J') ∧
      ∃ sigma : I ≃ I', ∀ i, p i = q (sigma i) := by
  classical
  let zeroJ : J → Bool := fun _ => false
  let zeroJ' : J' → Bool := fun _ => false
  let base : (I → Bool) × (J → Bool) := ((fun _ => false), zeroJ)
  have hrows (x y : (I → Bool) × (J → Bool)) :
      sameTransitionRow (halfKernel p) x y ↔
        sameTransitionRow (halfKernel q) (e x) (e y) :=
    same_transition_row_relabels (halfKernel p) (halfKernel q) e he x y
  have hcomponents (x y : (I → Bool) × (J → Bool)) :
      (e x).1 = (e y).1 ↔ x.1 = y.1 :=
    (half_rows_iff q hq hqh (e x) (e y)).symm.trans
      ((hrows x y).symm.trans (half_rows_iff p hp hph x y))

  -- The relabelling gives an actual equivalence of equal-row classes.
  have hcards := Fintype.card_congr
    (e.subtypeEquiv
      (p := fun y => sameTransitionRow (halfKernel p) base y)
      (q := fun y => sameTransitionRow (halfKernel q) (e base) y)
      (fun y => hrows base y))
  rw [half_class_size p hp hph base, half_class_size q hq hqh (e base)] at hcards
  have hhalf : Fintype.card J = Fintype.card J' :=
    (pow_right_strictMono₀ (by norm_num : (1 : ℕ) < 2)).injective hcards

  -- Choose one representative in each source row class. The image's core
  -- coordinate is independent of that representative, by hcomponents.
  let f : (I → Bool) → (I' → Bool) := fun x => (e (x, zeroJ)).1
  have hf_inj : Function.Injective f := by
    intro x y hxy
    exact (hcomponents (x, zeroJ) (y, zeroJ)).mp hxy
  have hf_surj : Function.Surjective f := by
    intro y
    let a := e.symm (y, zeroJ')
    refine ⟨a.1, ?_⟩
    have h := (hcomponents (a.1, zeroJ) a).mpr rfl
    simpa [f, a] using h
  let coreEquiv : (I → Bool) ≃ (I' → Bool) :=
    Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hcore : ∀ x y, cubeTransition p x y =
      cubeTransition q (coreEquiv x) (coreEquiv y) := by
    intro x y
    have h := he (x, zeroJ) (y, zeroJ)
    simp only [half_kernel_formula] at h
    rw [hhalf] at h
    have hd : (2 : ℝ) ^ Fintype.card J' ≠ 0 := by positivity
    field_simp [hd] at h
    exact h
  exact ⟨hhalf, switching_rates_identifiable p q hp hq hph hqh coreEquiv hcore⟩

end AllInterior
end IndependentSwitching
