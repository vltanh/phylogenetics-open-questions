module
public import YuleFit.DerivativeEnvelopes
public import YuleFit.ProbabilityTensors
@[expose] public noncomputable section
namespace YuleFit

 def cutoffCoefficient1 (a : ℝ) := (1+a/(1-a))/a
 def cutoffCoefficient2 (a θ : ℝ) :=
  (((θ/a+1/(1-a))*(1+a/(1-a))+1/(1-a)^2)/a)
 def cutoffCoefficient3 (a θ : ℝ) :=
  (((((θ/a+1/(1-a))^2+θ/a^2+1/(1-a)^2)*(1+a/(1-a)))+
    2*(θ/a+1/(1-a))/(1-a)^2+2/(1-a)^3)/a)
 def shapeCoefficient (a θ : ℝ) (r : ℕ) :=
  (a^(θ+1)*|Real.log a|^r+
    ((r:ℝ)*|Real.log a|^(r-1)+θ*|Real.log a|^r)*(1-a))/a^(θ+1)
 def probabilityCoefficient1 (a θ : ℝ) := cutoffCoefficient1 a+shapeCoefficient a θ 1
 def probabilityCoefficient2 (a θ : ℝ) :=
  cutoffCoefficient2 a θ+cutoffCoefficient1 a*|Real.log a|+shapeCoefficient a θ 2
 def probabilityCoefficient3 (a θ : ℝ) :=
  cutoffCoefficient3 a θ+(cutoffCoefficient2 a θ*|Real.log a|+cutoffCoefficient1 a/a)+
    cutoffCoefficient1 a*|Real.log a|^2+shapeCoefficient a θ 3

lemma cutoff_coefficient1_nonneg (a : ℝ) (ha : 0 < a) (hb : a < 1) : 0 ≤ cutoffCoefficient1 a := by
  unfold cutoffCoefficient1; positivity
lemma cutoff_coefficient2_nonneg (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ) : 0 ≤ cutoffCoefficient2 a θ := by
  unfold cutoffCoefficient2; positivity
lemma cutoff_coefficient3_nonneg (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ) : 0 ≤ cutoffCoefficient3 a θ := by
  unfold cutoffCoefficient3; positivity
lemma shape_coefficient_nonneg (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ) (r : ℕ) : 0 ≤ shapeCoefficient a θ r := by
  unfold shapeCoefficient; positivity

lemma partial_cutoff_normalized_bound (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ) (k : ℕ) :
    ‖partialA a θ k/prob a θ k‖ ≤ cutoffCoefficient1 a*(k+1:ℝ) := by
  rw [partial_cutoff_factor a θ hb k]
  have expr : edgeFactor a θ k*cutoffPolynomial a k/prob a θ k=
      (edgeFactor a θ k/prob a θ k)*cutoffPolynomial a k := by ring
  rw [expr,norm_mul]
  calc _  ≤  (1/a)*((1+a/(1-a))*(k+1:ℝ)) :=
      mul_le_mul (edge_normalized_bound a θ ha hb hθ k) (cutoff_polynomial_bound a ha hb k) (norm_nonneg _) (by positivity)
    _ = _ := by unfold cutoffCoefficient1; ring

lemma partial_shape_normalized_bound (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ) (k : ℕ) :
    ‖partialShape a θ k/prob a θ k‖ ≤ shapeCoefficient a θ 1 := by
  have bound := normalized_geometric_envelope a θ
    (a^(θ+1)*|Real.log a|+((1:ℝ)+θ*|Real.log a|)*(1-a)) ha hb hθ (by positivity)
    (partialShape a θ) 0 (fun j => by
      rw [partial_shape_as_log_integrals a θ ha hb j]
      simpa only [Nat.reduceSub,pow_zero,pow_one,Nat.cast_one,one_mul,mul_one] using
        shape_derivative_expression_envelope a θ ha hb hθ 1 j) k
  simpa only [shapeCoefficient,Nat.reduceSub,pow_zero,pow_one,Nat.cast_one,one_mul,mul_one] using bound

lemma second_shape_normalized_bound (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ) (k : ℕ) :
    ‖secondShape a θ k/prob a θ k‖ ≤ shapeCoefficient a θ 2 := by
  have bound := normalized_geometric_envelope a θ
    (a^(θ+1)*|Real.log a|^2+(2*|Real.log a|+θ*|Real.log a|^2)*(1-a)) ha hb hθ (by positivity)
    (secondShape a θ) 0 (fun j => by simpa only [pow_zero,mul_one] using second_shape_envelope a θ ha hb hθ j) k
  simpa only [shapeCoefficient,Nat.reduceSub,pow_zero,pow_one,Nat.cast_ofNat,mul_one] using bound

lemma third_shape_normalized_bound (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ) (k : ℕ) :
    ‖thirdShape a θ k/prob a θ k‖ ≤ shapeCoefficient a θ 3 := by
  have bound := normalized_geometric_envelope a θ
    (a^(θ+1)*|Real.log a|^3+(3*|Real.log a|^2+θ*|Real.log a|^3)*(1-a)) ha hb hθ (by positivity)
    (thirdShape a θ) 0 (fun j => by simpa only [pow_zero,mul_one] using third_shape_envelope a θ ha hb hθ j) k
  simpa only [shapeCoefficient,Nat.reduceSub,pow_zero,Nat.cast_ofNat,mul_one] using bound

lemma polynomial_bound_raise {x C : ℝ} (k r s : ℕ) (hC : 0 ≤ C) (h : x ≤ C*(k+1:ℝ)^r) (hrs : r ≤ s) :
    x ≤ C*(k+1:ℝ)^s := by
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hC
  exact pow_le_pow_right₀ (by have := Nat.cast_nonneg (α := ℝ) k; linarith) hrs

lemma mixed_normalized_bound (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ) (k : ℕ) :
    ‖(partialA a θ k*Real.log a)/prob a θ k‖ ≤
      (cutoffCoefficient1 a*|Real.log a|)*(k+1:ℝ) := by
  have expr : (partialA a θ k*Real.log a)/prob a θ k=
      (partialA a θ k/prob a θ k)*Real.log a := by ring
  rw [expr,norm_mul,Real.norm_eq_abs]
  calc _  ≤  (cutoffCoefficient1 a*(k+1:ℝ))*|Real.log a| :=
      mul_le_mul_of_nonneg_right (partial_cutoff_normalized_bound a θ ha hb hθ k) (abs_nonneg _)
    _ = _ := by ring

lemma mixed21_normalized_bound (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ) (k : ℕ) :
    ‖(secondCutoff a θ k*Real.log a+partialA a θ k/a)/prob a θ k‖ ≤
      (cutoffCoefficient2 a θ*|Real.log a|+cutoffCoefficient1 a/a)*(k+1:ℝ)^2 := by
  have expr : (secondCutoff a θ k*Real.log a+partialA a θ k/a)/prob a θ k=
      (secondCutoff a θ k/prob a θ k)*Real.log a+(partialA a θ k/prob a θ k)/a := by ring
  rw [expr]
  calc _  ≤  ‖(secondCutoff a θ k/prob a θ k)*Real.log a‖+‖(partialA a θ k/prob a θ k)/a‖ := norm_add_le _ _
    _ = ‖secondCutoff a θ k/prob a θ k‖*|Real.log a|+‖partialA a θ k/prob a θ k‖/a := by
      simp only [norm_mul,norm_div,Real.norm_of_nonneg ha.le]
      rw [Real.norm_eq_abs (Real.log a)]
    _  ≤  (cutoffCoefficient2 a θ*(k+1:ℝ)^2)*|Real.log a|+
          (cutoffCoefficient1 a*(k+1:ℝ)^2)/a := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (second_cutoff_normalized_bound a θ ha hb hθ k) (abs_nonneg _)
      · apply div_le_div_of_nonneg_right _ ha.le
        exact polynomial_bound_raise k 1 2 (cutoff_coefficient1_nonneg a ha hb)
          (by simpa only [pow_one] using partial_cutoff_normalized_bound a θ ha hb hθ k) (by norm_num)
    _ = _ := by ring

lemma mixed12_normalized_bound (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ) (k : ℕ) :
    ‖(partialA a θ k*(Real.log a)^2)/prob a θ k‖ ≤
      (cutoffCoefficient1 a*|Real.log a|^2)*(k+1:ℝ) := by
  have expr : (partialA a θ k*(Real.log a)^2)/prob a θ k=
      (partialA a θ k/prob a θ k)*(Real.log a)^2 := by ring
  rw [expr,norm_mul,norm_pow,Real.norm_eq_abs]
  calc _  ≤  (cutoffCoefficient1 a*(k+1:ℝ))*|Real.log a|^2 :=
      mul_le_mul_of_nonneg_right (partial_cutoff_normalized_bound a θ ha hb hθ k) (by positivity)
    _ = _ := by ring

lemma probability_coefficient_nonneg (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ) :
    0 ≤ probabilityCoefficient1 a θ ∧ 0 ≤ probabilityCoefficient2 a θ ∧ 0 ≤ probabilityCoefficient3 a θ := by
  have h1 := cutoff_coefficient1_nonneg a ha hb
  have h2 := cutoff_coefficient2_nonneg a θ ha hb hθ
  have h3 := cutoff_coefficient3_nonneg a θ ha hb hθ
  have s1 := shape_coefficient_nonneg a θ ha hb hθ 1
  have s2 := shape_coefficient_nonneg a θ ha hb hθ 2
  have s3 := shape_coefficient_nonneg a θ ha hb hθ 3
  dsimp [probabilityCoefficient1,probabilityCoefficient2,probabilityCoefficient3]
  exact ⟨by positivity,by positivity,by positivity⟩

lemma polynomial_bound_extend {x C D : ℝ} (k r : ℕ) (h : x ≤ C*(k+1:ℝ)^r) (hCD : C ≤ D) :
    x ≤ D*(k+1:ℝ)^r := h.trans (mul_le_mul_of_nonneg_right hCD (by positivity))

lemma probability_partial_normalized_bound (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ)
    (k : ℕ) (i : Fin 2) :
    ‖probabilityPartial (a,θ) k i/prob a θ k‖ ≤ probabilityCoefficient1 a θ*(k+1:ℝ) := by
  have c1 := cutoff_coefficient1_nonneg a ha hb
  have s1 := shape_coefficient_nonneg a θ ha hb hθ 1
  fin_cases i
  · exact (partial_cutoff_normalized_bound a θ ha hb hθ k).trans
      (mul_le_mul_of_nonneg_right (by dsimp [probabilityCoefficient1]; linarith) (by positivity))
  · change ‖partialShape a θ k/prob a θ k‖ ≤ _
    have lifted := polynomial_bound_raise k 0 1 s1
      (by simpa only [pow_zero,mul_one] using partial_shape_normalized_bound a θ ha hb hθ k) (by norm_num)
    simpa only [pow_one] using polynomial_bound_extend k 1 lifted (show shapeCoefficient a θ 1 ≤ probabilityCoefficient1 a θ by
      dsimp [probabilityCoefficient1]; linarith)

lemma probability_second_normalized_bound (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ)
    (k : ℕ) (i j : Fin 2) :
    ‖probabilitySecond (a,θ) k i j/prob a θ k‖ ≤ probabilityCoefficient2 a θ*(k+1:ℝ)^2 := by
  have c1 := cutoff_coefficient1_nonneg a ha hb
  have c2 := cutoff_coefficient2_nonneg a θ ha hb hθ
  have s2 := shape_coefficient_nonneg a θ ha hb hθ 2
  have m0 : 0 ≤ cutoffCoefficient1 a*|Real.log a| := by positivity
  have mixed := polynomial_bound_extend k 2
    (polynomial_bound_raise k 1 2 m0
      (by simpa only [pow_one] using mixed_normalized_bound a θ ha hb hθ k) (by norm_num))
    (show cutoffCoefficient1 a*|Real.log a| ≤ probabilityCoefficient2 a θ by
      dsimp [probabilityCoefficient2]; linarith)
  fin_cases i <;> fin_cases j
  · exact polynomial_bound_extend k 2 (second_cutoff_normalized_bound a θ ha hb hθ k)
      (show cutoffCoefficient2 a θ ≤ probabilityCoefficient2 a θ by dsimp [probabilityCoefficient2]; linarith)
  · exact mixed
  · exact mixed
  · change ‖secondShape a θ k/prob a θ k‖ ≤ _
    exact polynomial_bound_extend k 2
      (polynomial_bound_raise k 0 2 s2 (by simpa only [pow_zero,mul_one] using second_shape_normalized_bound a θ ha hb hθ k) (by norm_num))
      (show shapeCoefficient a θ 2 ≤ probabilityCoefficient2 a θ by dsimp [probabilityCoefficient2]; linarith)

lemma probability_third_normalized_bound (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ)
    (k : ℕ) (i j l : Fin 2) :
    ‖probabilityThird (a,θ) k i j l/prob a θ k‖ ≤ probabilityCoefficient3 a θ*(k+1:ℝ)^3 := by
  have c1 := cutoff_coefficient1_nonneg a ha hb
  have c2 := cutoff_coefficient2_nonneg a θ ha hb hθ
  have c3 := cutoff_coefficient3_nonneg a θ ha hb hθ
  have s3 := shape_coefficient_nonneg a θ ha hb hθ 3
  have m21 : 0 ≤ cutoffCoefficient2 a θ*|Real.log a|+cutoffCoefficient1 a/a := by positivity
  have m12 : 0 ≤ cutoffCoefficient1 a*|Real.log a|^2 := by positivity
  have b21 := polynomial_bound_extend k 3
    (polynomial_bound_raise k 2 3 m21 (mixed21_normalized_bound a θ ha hb hθ k) (by norm_num))
    (show cutoffCoefficient2 a θ*|Real.log a|+cutoffCoefficient1 a/a ≤ probabilityCoefficient3 a θ by
      dsimp [probabilityCoefficient3]; linarith)
  have b12 := polynomial_bound_extend k 3
    (polynomial_bound_raise k 1 3 m12 (by simpa only [pow_one] using mixed12_normalized_bound a θ ha hb hθ k) (by norm_num))
    (show cutoffCoefficient1 a*|Real.log a|^2 ≤ probabilityCoefficient3 a θ by
      dsimp [probabilityCoefficient3]; linarith)
  have b30 := polynomial_bound_extend k 3 (third_cutoff_normalized_bound a θ ha hb hθ k)
    (show cutoffCoefficient3 a θ ≤ probabilityCoefficient3 a θ by dsimp [probabilityCoefficient3]; linarith)
  have b03 := polynomial_bound_extend k 3
    (polynomial_bound_raise k 0 3 s3 (by simpa only [pow_zero,mul_one] using third_shape_normalized_bound a θ ha hb hθ k) (by norm_num))
    (show shapeCoefficient a θ 3 ≤ probabilityCoefficient3 a θ by dsimp [probabilityCoefficient3]; linarith)
  fin_cases i <;> fin_cases j <;> fin_cases l
  · exact b30
  · exact b21
  · exact b21
  · exact b12
  · exact b21
  · exact b12
  · exact b12
  · exact b03

lemma probability_coefficients_continuousAt (a θ : ℝ) (ha : 0 < a) (hb : a < 1) :
    ContinuousAt (fun q : ℝ × ℝ => probabilityCoefficient1 q.1 q.2) (a,θ) ∧
    ContinuousAt (fun q : ℝ × ℝ => probabilityCoefficient2 q.1 q.2) (a,θ) ∧
    ContinuousAt (fun q : ℝ × ℝ => probabilityCoefficient3 q.1 q.2) (a,θ) := by
  have apow : ContinuousAt (fun q : ℝ × ℝ => q.1^(q.2+1)) (a,θ) :=
    ContinuousAt.rpow (by fun_prop) (by fun_prop) (Or.inl ha.ne')
  have logs : ContinuousAt (fun q : ℝ × ℝ => |Real.log q.1|) (a,θ) :=
    (continuous_fst.continuousAt.log ha.ne').abs
  have ca : (a:ℝ) ≠ 0 := ha.ne'
  have ba : (1-a:ℝ) ≠ 0 := (sub_pos.mpr hb).ne'
  have pa : a^(θ+1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  constructor
  · unfold probabilityCoefficient1 cutoffCoefficient1 shapeCoefficient
    fun_prop (disch := simp [ca,ba])
  constructor
  · unfold probabilityCoefficient2 cutoffCoefficient1 cutoffCoefficient2 shapeCoefficient
    fun_prop (disch := simp [ca,ba])
  · unfold probabilityCoefficient3 cutoffCoefficient1 cutoffCoefficient2 cutoffCoefficient3 shapeCoefficient
    fun_prop (disch := simp [ca,ba])

/-- Uniform polynomial bounds for all three actual derivative tensors on a compact parameter rectangle. -/
lemma probability_tensors_locally_bounded (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Set.Icc (a/2) ((a+1)/2) ×ˢ Set.Icc (θ/2) (θ+1), ∀ k : ℕ,
      (∀ i, ‖probabilityPartial q k i/prob q.1 q.2 k‖ ≤ C*(k+1:ℝ)) ∧
      (∀ i j, ‖probabilitySecond q k i j/prob q.1 q.2 k‖ ≤ C*(k+1:ℝ)^2) ∧
      (∀ i j l, ‖probabilityThird q k i j l/prob q.1 q.2 k‖ ≤ C*(k+1:ℝ)^3) := by
  let K := Set.Icc (a/2) ((a+1)/2) ×ˢ Set.Icc (θ/2) (θ+1)
  have cont (i : Fin 3) : ContinuousOn (fun q : ℝ × ℝ =>
      (![probabilityCoefficient1 q.1 q.2,probabilityCoefficient2 q.1 q.2,probabilityCoefficient3 q.1 q.2]) i) K := by
    intro q hq
    have q0 : 0 < q.1 := by have := hq.1.1; linarith
    have q1 : q.1 < 1 := by have := hq.1.2; linarith
    have h := probability_coefficients_continuousAt q.1 q.2 q0 q1
    fin_cases i
    · exact h.1.continuousWithinAt
    · exact h.2.1.continuousWithinAt
    · exact h.2.2.continuousWithinAt
  obtain ⟨C1,b1⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (cont 0)
  obtain ⟨C2,b2⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (cont 1)
  obtain ⟨C3,b3⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (cont 2)
  refine ⟨|C1|+|C2|+|C3|+1,by positivity,fun q hq k => ?_⟩
  have q0 : 0 < q.1 := by have := hq.1.1; linarith
  have q1 : q.1 < 1 := by have := hq.1.2; linarith
  have qθ : 0 < q.2 := by have := hq.2.1; linarith
  have bounds : probabilityCoefficient1 q.1 q.2 ≤ |C1|+|C2|+|C3|+1 ∧
      probabilityCoefficient2 q.1 q.2 ≤ |C1|+|C2|+|C3|+1 ∧
      probabilityCoefficient3 q.1 q.2 ≤ |C1|+|C2|+|C3|+1 := by
    have h1 := (le_abs_self (probabilityCoefficient1 q.1 q.2)).trans (b1 q hq)
    have h2 := (le_abs_self (probabilityCoefficient2 q.1 q.2)).trans (b2 q hq)
    have h3 := (le_abs_self (probabilityCoefficient3 q.1 q.2)).trans (b3 q hq)
    exact ⟨by linarith [le_abs_self C1,abs_nonneg C2,abs_nonneg C3],
      by linarith [le_abs_self C2,abs_nonneg C1,abs_nonneg C3],
      by linarith [le_abs_self C3,abs_nonneg C1,abs_nonneg C2]⟩
  refine ⟨fun i => ?_,fun i j => ?_,fun i j l => ?_⟩
  · exact (probability_partial_normalized_bound q.1 q.2 q0 q1 qθ k i).trans
      (mul_le_mul_of_nonneg_right bounds.1 (by positivity))
  · exact polynomial_bound_extend k 2 (probability_second_normalized_bound q.1 q.2 q0 q1 qθ k i j) bounds.2.1
  · exact polynomial_bound_extend k 3 (probability_third_normalized_bound q.1 q.2 q0 q1 qθ k i j l) bounds.2.2

end YuleFit
