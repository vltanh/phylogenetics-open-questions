import PlanarFan.Analysis

open scoped BigOperators Topology ENNReal
open Filter

noncomputable section
open scoped Classical

namespace PlanarFan

/-- Positive-time samples identify every coefficient of a finite exponential mixture.
No positivity assumption on the coefficients is used. -/
theorem exponential_samples_identify {n : ℕ} (rates weights : Fin n → ℝ)
    (hr : Function.Injective rates)
    (h : ∀ k : Fin n,
      (∑ j, weights j * Real.exp (-rates j * ((k.val : ℝ)+1))) = 0) :
    weights = 0 := by
  let nodes : Fin n → ℝ := fun j => Real.exp (-rates j)
  let v : Fin n → ℝ := fun j => weights j * nodes j
  have hn : Function.Injective nodes := by
    intro i j hij
    apply hr
    have he : -rates i = -rates j := Real.exp_injective hij
    linarith
  have hp : ∀ k : Fin n, (∑ j, v j * nodes j ^ k.val) = 0 := by
    intro k
    convert h k using 1
    apply Finset.sum_congr rfl
    intro j _
    dsimp [v,nodes]
    have he : -rates j * ((k.val : ℝ)+1) = -rates j + (k.val : ℝ)*(-rates j) := by ring
    rw [he, Real.exp_add, Real.exp_natCast_mul]
    ring
  have hv : v = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hn hp
  funext j
  have hz : weights j * nodes j = 0 := congrFun hv j
  exact (mul_eq_zero.mp hz).resolve_right (Real.exp_ne_zero _)

/-- The grouped normal-tail representation has a finite, exact identifiability certificate.
There are n positive distinct slopes, one possible linear term, and a constant. -/
theorem finite_profile_certificate {n : ℕ} (c w : Fin n → ℝ) (A D : ℝ)
    (hc : ∀ i, 0 < c i) (hinj : Function.Injective c)
    (hs : ∀ k : Fin (n+1), profileSlope c w D (samplePoint k.val) = 0)
    (hv : tailProfile c w A D 1 = 0) :
    w = 0 ∧ D = 0 ∧ A = 0 := by
  let rates : Fin (n+1) → ℝ := Fin.cons 0 (fun i => (c i)^2)
  let weights : Fin (n+1) → ℝ := Fin.cons (D*normalizer) (fun i => -(w i*c i))
  have hr : Function.Injective rates := by
    apply Fin.cons_injective_of_injective
    · rintro ⟨i, hi⟩
      have hpos : 0 < (c i)^2 := sq_pos_of_pos (hc i)
      linarith
    · intro i j hij
      apply hinj
      nlinarith [hc i, hc j]
  have hm : ∀ k : Fin (n+1),
      (∑ j, weights j * Real.exp (-rates j * ((k.val : ℝ)+1))) = 0 := by
    intro k
    have h := hs k
    have hexp (i : Fin n) :
        Real.exp (-((c i * samplePoint k.val)^2)/2) =
          Real.exp (-(c i)^2 * ((k.val : ℝ)+1)) := by
      congr 1
      rw [mul_pow, samplePoint_sq]
      ring
    dsimp [profileSlope, normalPdf] at h
    simp_rw [hexp] at h
    have hscaled :
        D*normalizer - ∑ i, w i*c i*Real.exp (-(c i)^2*((k.val : ℝ)+1)) = 0 := by
      have hmult := congrArg (fun z : ℝ => z*normalizer) h
      simp only [sub_mul, Finset.sum_mul, zero_mul] at hmult
      convert hmult using 1
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      field_simp [normalizer_ne_zero]
    simpa [rates, weights, Fin.sum_univ_succ, Finset.sum_neg_distrib, sub_eq_add_neg,
      neg_mul] using hscaled
  have hw := exponential_samples_identify rates weights hr hm
  have hD : D = 0 := by
    have hzero : D*normalizer = 0 := by simpa [weights] using congrFun hw 0
    exact (mul_eq_zero.mp hzero).resolve_right normalizer_ne_zero
  have hw0 : w = 0 := by
    funext i
    have hh : -(w i*c i) = 0 := by simpa [weights] using congrFun hw i.succ
    have hh' : w i*c i = 0 := neg_eq_zero.mp hh
    exact (mul_eq_zero.mp hh').resolve_right (ne_of_gt (hc i))
  refine ⟨hw0,hD,?_⟩
  simpa [tailProfile,hw0,hD] using hv

/-- Function equality on the positive half-line implies equality of all grouped coefficients. -/
theorem normal_tail_profile_unique {n : ℕ} (c w : Fin n → ℝ) (A D : ℝ)
    (hc : ∀ i, 0 < c i) (hinj : Function.Injective c)
    (hzero : ∀ x : ℝ, 0 < x → tailProfile c w A D x = 0) :
    w = 0 ∧ D = 0 ∧ A = 0 := by
  apply finite_profile_certificate c w A D hc hinj
  · intro k
    let x := samplePoint k.val
    have hx : 0 < x := samplePoint_pos k.val
    have he : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 x] tailProfile c w A D := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      exact (hzero y hy).symm
    have hd := (tailProfile_hasDerivAt c w A D x).congr_of_eventuallyEq he
    have hd0 := hasDerivAt_const x (0 : ℝ)
    exact hd.unique hd0
  · exact hzero 1 zero_lt_one

lemma profile_sub {n : ℕ} (c w v : Fin n → ℝ) (A D B E x : ℝ) :
    tailProfile c (w-v) (A-B) (D-E) x =
      tailProfile c w A D x - tailProfile c v B E x := by
  dsimp [tailProfile]
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

/-- Same positive support, arbitrary signed coefficients; no asymptotic limit is needed. -/
theorem normal_tail_profiles_equal_iff {n : ℕ} (c w v : Fin n → ℝ)
    (A D B E : ℝ) (hc : ∀ i, 0 < c i) (hinj : Function.Injective c) :
    (∀ x : ℝ, 0 < x → tailProfile c w A D x = tailProfile c v B E x) ↔
      w = v ∧ D = E ∧ A = B := by
  constructor
  · intro heq
    have hz : ∀ x : ℝ, 0 < x → tailProfile c (w-v) (A-B) (D-E) x = 0 := by
      intro x hx
      rw [profile_sub, heq x hx, sub_self]
    obtain ⟨hw,hD,hA⟩ := normal_tail_profile_unique c (w-v) (A-B) (D-E) hc hinj hz
    exact ⟨sub_eq_zero.mp hw, sub_eq_zero.mp hD, sub_eq_zero.mp hA⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact fun _ _ => rfl

end PlanarFan
