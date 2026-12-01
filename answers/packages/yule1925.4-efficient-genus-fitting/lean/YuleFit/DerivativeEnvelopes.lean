module
public import YuleFit.CutoffDerivatives
public import YuleFit.ShapeDerivatives
@[expose] public noncomputable section
namespace YuleFit
open scoped Interval

lemma log_kernel_uniform_bound (a θ u : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0≤θ)
    (hu : u ∈ Set.Icc a 1) (m : ℕ) : ‖u^θ*(Real.log u)^m‖≤|Real.log a|^m := by
  have upos := ha.trans_le hu.1
  have logs : |Real.log u|≤|Real.log a| := by
    rw [abs_of_nonpos (Real.log_nonpos upos.le hu.2),abs_of_neg (Real.log_neg ha hb)]
    linarith [(Real.log_le_log_iff ha upos).mpr hu.1]
  rw [norm_mul,norm_pow,Real.norm_of_nonneg (Real.rpow_nonneg upos.le θ),Real.norm_eq_abs]
  calc u^θ*|Real.log u|^m ≤ 1*|Real.log a|^m :=
         mul_le_mul (Real.rpow_le_one upos.le hu.2 hθ)
           (pow_le_pow_left₀ (abs_nonneg _) logs m) (pow_nonneg (abs_nonneg _) m) zero_le_one
       _ = _ := one_mul _

lemma shape_log_integral_explicit (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0≤θ) (m k : ℕ) :
    ‖shapeLogIntegral a θ m k‖≤((1-a)*|Real.log a|^m)*(1-a)^k := by
  calc
    _ ≤ (|Real.log a|^m*(1-a)^k)*|1-a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro u hu
      rw [Set.uIoc_of_le hb.le] at hu
      rw [norm_mul,norm_pow,Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
      apply mul_le_mul (log_kernel_uniform_bound a θ u ha hb hθ ⟨hu.1.le,hu.2⟩ m)
        (pow_le_pow_left₀ (sub_nonneg.mpr hu.2) (by linarith [hu.1]) k)
        (pow_nonneg (sub_nonneg.mpr hu.2) k) (pow_nonneg (abs_nonneg _) m)
    _ = _ := by rw [abs_of_pos (sub_pos.mpr hb)]; ring

lemma normalized_geometric_envelope (a θ C : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (hC : 0≤C) (f : ℕ → ℝ) (m : ℕ)
    (bound : ∀ k : ℕ,‖f k‖≤C*(k+1:ℝ)^m*(1-a)^k) (k : ℕ) :
    ‖f k/prob a θ k‖≤(C/a^(θ+1))*(k+1:ℝ)^m := by
  have hp := prob_positive_core a θ ha hb hθ k
  rw [norm_div,Real.norm_of_nonneg hp.le]
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ C*(k+1:ℝ)^m*(1-a)^k := bound k
    _ = ((C/a^(θ+1))*(k+1:ℝ)^m)*(a^(θ+1)*(1-a)^k) := by field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (prob_atom_lower a θ ha hb hθ k) (by positivity)

lemma edge_normalized_bound (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) :
    ‖edgeFactor a θ k/prob a θ k‖≤1/a := by
  have hp := prob_positive_core a θ ha hb hθ k
  have lower := prob_atom_lower a θ ha hb hθ k
  rw [Real.rpow_add ha,Real.rpow_one] at lower
  rw [norm_div,Real.norm_of_nonneg (by unfold edgeFactor; positivity),Real.norm_of_nonneg hp.le]
  apply (div_le_div_iff₀ hp ha).mpr
  unfold edgeFactor
  nlinarith [lower]

lemma shape_derivative_expression_envelope (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (r k : ℕ) :
    ‖tailAtom a θ k*(Real.log a)^r+(r:ℝ)*shapeLogIntegral a θ (r-1) k+
        θ*shapeLogIntegral a θ r k‖≤
      (a^(θ+1)*|Real.log a|^r+
        ((r:ℝ)*|Real.log a|^(r-1)+θ*|Real.log a|^r)*(1-a))*(1-a)^k := by
  calc
    _ ≤ ‖tailAtom a θ k*(Real.log a)^r+(r:ℝ)*shapeLogIntegral a θ (r-1) k‖+
        ‖θ*shapeLogIntegral a θ r k‖ := norm_add_le _ _
    _ ≤ (‖tailAtom a θ k*(Real.log a)^r‖+‖(r:ℝ)*shapeLogIntegral a θ (r-1) k‖)+
        ‖θ*shapeLogIntegral a θ r k‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = a^(θ+1)*(1-a)^k*|Real.log a|^r+
        (r:ℝ)*‖shapeLogIntegral a θ (r-1) k‖+θ*‖shapeLogIntegral a θ r k‖ := by
      simp only [norm_mul,norm_pow,tailAtom,Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),
        Real.norm_of_nonneg (sub_pos.mpr hb).le,Real.norm_of_nonneg hθ.le,
        Real.norm_of_nonneg (Nat.cast_nonneg (α := ℝ) r),Real.norm_eq_abs]
    _ ≤ a^(θ+1)*(1-a)^k*|Real.log a|^r+
        (r:ℝ)*(((1-a)*|Real.log a|^(r-1))*(1-a)^k)+
          θ*(((1-a)*|Real.log a|^r)*(1-a)^k) := by
      gcongr
      · exact shape_log_integral_explicit a θ ha hb hθ.le (r-1) k
      · exact shape_log_integral_explicit a θ ha hb hθ.le r k
    _ = _ := by ring

lemma second_shape_envelope (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) :
    ‖secondShape a θ k‖≤
      (a^(θ+1)*|Real.log a|^2+(2*|Real.log a|+θ*|Real.log a|^2)*(1-a))*(1-a)^k := by
  simpa only [secondShape,Nat.reduceSub,pow_one,Nat.cast_ofNat] using
    shape_derivative_expression_envelope a θ ha hb hθ 2 k

lemma third_shape_envelope (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) :
    ‖thirdShape a θ k‖≤
      (a^(θ+1)*|Real.log a|^3+(3*|Real.log a|^2+θ*|Real.log a|^3)*(1-a))*(1-a)^k := by
  simpa only [thirdShape,Nat.reduceSub,Nat.cast_ofNat] using
    shape_derivative_expression_envelope a θ ha hb hθ 3 k

lemma cutoff_polynomial_bound (a : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    ‖cutoffPolynomial a k‖≤(1+a/(1-a))*(k+1:ℝ) := by
  unfold cutoffPolynomial
  calc
    _ ≤ ‖(1:ℝ)‖+‖(k:ℝ)*a/(1-a)‖ := norm_sub_le _ _
    _ = 1+(k:ℝ)*a/(1-a) := by
      rw [norm_one,Real.norm_of_nonneg (by positivity)]
    _ ≤ 1+(k:ℝ)*a/(1-a)+((k:ℝ)+a/(1-a)) :=
      le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

lemma edge_log_derivative_bound (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) :
    ‖edgeLogDerivative a θ k‖≤(θ/a+1/(1-a))*(k+1:ℝ) := by
  unfold edgeLogDerivative
  calc
    _ ≤ ‖θ/a‖+‖(k:ℝ)/(1-a)‖ := norm_sub_le _ _
    _ = θ/a+(k:ℝ)/(1-a) := by rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
    _ ≤ θ/a+(k:ℝ)/(1-a)+((k:ℝ)*(θ/a)+1/(1-a)) :=
      le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

lemma second_cutoff_normalized_bound (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) :
    ‖secondCutoff a θ k/prob a θ k‖≤
      (((θ/a+1/(1-a))*(1+a/(1-a))+1/(1-a)^2)/a)*(k+1:ℝ)^2 := by
  let C := (θ/a+1/(1-a))*(1+a/(1-a))+1/(1-a)^2
  have core : ‖edgeLogDerivative a θ k*cutoffPolynomial a k-(k:ℝ)/(1-a)^2‖≤C*(k+1:ℝ)^2 := by
    calc
      _ ≤ ‖edgeLogDerivative a θ k‖*‖cutoffPolynomial a k‖+‖(k:ℝ)/(1-a)^2‖ := by
        simpa only [norm_mul] using norm_sub_le (edgeLogDerivative a θ k*cutoffPolynomial a k) ((k:ℝ)/(1-a)^2)
      _ ≤ ((θ/a+1/(1-a))*(k+1:ℝ))*((1+a/(1-a))*(k+1:ℝ))+(k:ℝ)/(1-a)^2 := by
        apply add_le_add
        · exact mul_le_mul (edge_log_derivative_bound a θ ha hb hθ k)
            (cutoff_polynomial_bound a ha hb k) (norm_nonneg _) (by positivity)
        · rw [Real.norm_of_nonneg (by positivity : 0≤(k:ℝ)/(1-a)^2)]
      _ ≤ ((θ/a+1/(1-a))*(k+1:ℝ))*((1+a/(1-a))*(k+1:ℝ))+
          (1/(1-a)^2)*(k+1:ℝ)^2 := by
        apply add_le_add le_rfl
        calc
          (k:ℝ)/(1-a)^2 = (1/(1-a)^2)*(k:ℝ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) k,sq_nonneg (k:ℝ)]) (by positivity)
      _ = _ := by dsimp [C]; ring
  have expression : secondCutoff a θ k/prob a θ k=
      (edgeFactor a θ k/prob a θ k)*(edgeLogDerivative a θ k*cutoffPolynomial a k-(k:ℝ)/(1-a)^2) := by
    unfold secondCutoff
    ring
  rw [expression,norm_mul]
  calc
    _ ≤ (1/a)*(C*(k+1:ℝ)^2) := mul_le_mul (edge_normalized_bound a θ ha hb hθ k) core (norm_nonneg _) (by positivity)
    _ = _ := by dsimp [C]; ring

lemma third_cutoff_normalized_bound (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) :
    ‖thirdCutoff a θ k/prob a θ k‖≤
      (((((θ/a+1/(1-a))^2+θ/a^2+1/(1-a)^2)*(1+a/(1-a)))+
        2*(θ/a+1/(1-a))/(1-a)^2+2/(1-a)^3)/a)*(k+1:ℝ)^3 := by
  let N : ℝ := (k+1:ℝ)
  let Q := θ/a+1/(1-a)
  let P := 1+a/(1-a)
  let E := Q^2+θ/a^2+1/(1-a)^2
  have n1 : 1≤N := by dsimp [N]; have := Nat.cast_nonneg (α := ℝ) k; linarith
  have nk : (k:ℝ)≤N := by dsimp [N]; linarith
  have q0 : 0≤Q := by dsimp [Q]; positivity
  have p0 : 0≤P := by dsimp [P]; positivity
  have e0 : 0≤E := by dsimp [E]; positivity
  have n0 : 0≤N := zero_le_one.trans n1
  have power12 : N≤N^2 := by simpa only [pow_one] using pow_le_pow_right₀ n1 (by norm_num : 1≤2)
  have power23 : N^2≤N^3 := pow_le_pow_right₀ n1 (by norm_num : 2≤3)
  have power13 : N≤N^3 := power12.trans power23
  have power02 : 1≤N^2 := one_le_pow₀ n1
  have bQ : ‖edgeLogDerivative a θ k‖≤Q*N := edge_log_derivative_bound a θ ha hb hθ k
  have bP : ‖cutoffPolynomial a k‖≤P*N := cutoff_polynomial_bound a ha hb k
  have bE : ‖(edgeLogDerivative a θ k)^2-θ/a^2-(k:ℝ)/(1-a)^2‖≤E*N^2 := by
    calc
      _ ≤ ‖(edgeLogDerivative a θ k)^2-θ/a^2‖+‖(k:ℝ)/(1-a)^2‖ := norm_sub_le _ _
      _ ≤ (‖edgeLogDerivative a θ k‖^2+θ/a^2)+(k:ℝ)/(1-a)^2 := by
        apply add_le_add
        · have triangle := norm_sub_le ((edgeLogDerivative a θ k)^2) (θ/a^2)
          rw [norm_pow,Real.norm_of_nonneg (by positivity : 0≤θ/a^2)] at triangle
          exact triangle
        · rw [Real.norm_of_nonneg (by positivity : 0≤(k:ℝ)/(1-a)^2)]
      _ ≤ (Q*N)^2+(θ/a^2)*N^2+(1/(1-a)^2)*N^2 := by
        apply add_le_add
        · apply add_le_add
          · exact pow_le_pow_left₀ (norm_nonneg _) bQ 2
          · exact le_mul_of_one_le_right (by positivity) power02
        · calc
            (k:ℝ)/(1-a)^2 = (1/(1-a)^2)*(k:ℝ) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (nk.trans power12) (by positivity)
      _ = E*N^2 := by dsimp [E]; ring
  have bTerm2 : ‖2*edgeLogDerivative a θ k*(k:ℝ)/(1-a)^2‖≤(2*Q/(1-a)^2)*N^3 := by
    calc
      _ = 2*‖edgeLogDerivative a θ k‖*(k:ℝ)/(1-a)^2 := by
        simp only [norm_div,norm_mul,norm_pow,Real.norm_of_nonneg (sub_pos.mpr hb).le,
          Real.norm_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
        norm_num
      _ ≤ 2*(Q*N)*N/(1-a)^2 := by gcongr
      _ = (2*Q/(1-a)^2)*N^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left power23 (by positivity)
  have bTerm3 : ‖2*(k:ℝ)/(1-a)^3‖≤(2/(1-a)^3)*N^3 := by
    rw [Real.norm_of_nonneg (by positivity : 0≤2*(k:ℝ)/(1-a)^3)]
    calc
      _ = (2/(1-a)^3)*(k:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (nk.trans power13) (by positivity)
  have core : ‖((edgeLogDerivative a θ k)^2-θ/a^2-(k:ℝ)/(1-a)^2)*cutoffPolynomial a k-
      2*edgeLogDerivative a θ k*(k:ℝ)/(1-a)^2-2*(k:ℝ)/(1-a)^3‖≤
      (E*P+2*Q/(1-a)^2+2/(1-a)^3)*N^3 := by
    calc
      _ ≤ ‖((edgeLogDerivative a θ k)^2-θ/a^2-(k:ℝ)/(1-a)^2)*cutoffPolynomial a k-
            2*edgeLogDerivative a θ k*(k:ℝ)/(1-a)^2‖+‖2*(k:ℝ)/(1-a)^3‖ := norm_sub_le _ _
      _ ≤ (‖(edgeLogDerivative a θ k)^2-θ/a^2-(k:ℝ)/(1-a)^2‖*‖cutoffPolynomial a k‖+
            ‖2*edgeLogDerivative a θ k*(k:ℝ)/(1-a)^2‖)+‖2*(k:ℝ)/(1-a)^3‖ := by
        apply add_le_add _ le_rfl
        have triangle := norm_sub_le
          (((edgeLogDerivative a θ k)^2-θ/a^2-(k:ℝ)/(1-a)^2)*cutoffPolynomial a k)
          (2*edgeLogDerivative a θ k*(k:ℝ)/(1-a)^2)
        rw [norm_mul] at triangle
        exact triangle
      _ ≤ ((E*N^2)*(P*N)+(2*Q/(1-a)^2)*N^3)+(2/(1-a)^3)*N^3 := by
        exact add_le_add (add_le_add (mul_le_mul bE bP (norm_nonneg _) (by positivity)) bTerm2) bTerm3
      _ = _ := by ring
  have expression : thirdCutoff a θ k/prob a θ k=
      (edgeFactor a θ k/prob a θ k)*
        (((edgeLogDerivative a θ k)^2-θ/a^2-(k:ℝ)/(1-a)^2)*cutoffPolynomial a k-
          2*edgeLogDerivative a θ k*(k:ℝ)/(1-a)^2-2*(k:ℝ)/(1-a)^3) := by
    unfold thirdCutoff
    ring
  rw [expression,norm_mul]
  calc
    _ ≤ (1/a)*((E*P+2*Q/(1-a)^2+2/(1-a)^3)*N^3) :=
      mul_le_mul (edge_normalized_bound a θ ha hb hθ k) core (norm_nonneg _) (by positivity)
    _ = _ := by dsimp [E,P,Q,N]; ring

end YuleFit
