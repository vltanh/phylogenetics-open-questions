module
public import WindowEntropy.Defs
public section
noncomputable section
namespace WindowEntropy

theorem divergence_phi {A : Type*} [Fintype A] (p q : A → ℝ)
    (qp : ∀ a,0<q a) (ps : ∑ a,p a=1) (qs : ∑ a,q a=1) :
    kl p q = ∑ a,q a*phi (p a/q a) := by
  unfold kl phi
  have term (a) : q a * (p a/q a*Real.log (p a/q a)-p a/q a+1) =
      p a*Real.log (p a/q a)-p a+q a := by field_simp [ne_of_gt (qp a)]
  simp_rw [term]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,ps,qs]
  ring

theorem scalar_bounds (B z : ℝ) (hB : 1<B) (hz : 0≤z) (upper : z≤B) :
    gamma B*(z-1)^2≤phi z ∧ phi z≤(z-1)^2 := by
  -- Compare the Taylor-remainder integral pointwise, taking the continuous
  -- extension at zero and one.
  sorry

theorem kl_bounds {A : Type*} [Fintype A] (p q : A → ℝ) (B : ℝ)
    (hB : 1<B) (pp : ∀ a,0≤p a) (qp : ∀ a,0<q a)
    (ps : ∑ a,p a=1) (qs : ∑ a,q a=1) (hb : ∀ a,p a/q a≤B) :
    gamma B*energy p q≤kl p q ∧ kl p q≤energy p q := by
  rw [divergence_phi p q qp ps qs]
  unfold energy
  rw [Finset.mul_sum]
  have square (a) : (p a-q a)^2/q a=q a*(p a/q a-1)^2 := by field_simp [ne_of_gt (qp a)]
  simp_rw [square]
  constructor <;> apply Finset.sum_le_sum <;> intro a _
  · have h := (scalar_bounds B _ hB (div_nonneg (pp a) (qp a).le) (hb a)).1
    simpa [mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_left h (qp a).le
  · exact mul_le_mul_of_nonneg_left (scalar_bounds B _ hB (div_nonneg (pp a) (qp a).le) (hb a)).2 (qp a).le

theorem binary_bounds (u : ℝ) (hu : |u|≤1) :
    u^2/2 ≤ ((1+u)*Real.log (1+u)+(1-u)*Real.log (1-u))/2 ∧
    ((1+u)*Real.log (1+u)+(1-u)*Real.log (1-u))/2 ≤ Real.log 2*u^2 := by
  -- Expand the derivative into its positive even-power integral series.
  sorry

theorem walsh_point (b : Nat) (a x : Finset (Fin b)) :
    coeff (fun j => walsh x j) a = if a=x then 1 else 0 := by
  -- The character sum vanishes by toggling a bit in the symmetric difference.
  sorry

theorem affine_coefficients (b : Nat) (s : Finset (Fin b) → ℝ)
    (one : s ∅=1) (signs : ∀ j, |s j|=1) :
    (∑ a,coeff s a)=1 ∧ (∑ a,(coeff s a)^2)=1 ∧
    (∑ a,|coeff s a|)^2 ≤ (2:ℝ)^b := by
  -- Apply character orthogonality twice followed by finite Cauchy–Schwarz.
  sorry

theorem support_bound {d : Nat}
    (u U V : Space d) (D H : ℝ) (hd : 0≤D) (hH : 0≤H)
    (decomp : u=(1+D)•U-D•V) (boundU : |inner ℝ u U|≤H)
    (boundV : |inner ℝ u V|≤H) : ‖u‖^2≤(1+2*D)*H := by
  calc
    ‖u‖^2=inner ℝ u u := (real_inner_self_eq_norm_sq u).symm
    _= (1+D)*inner ℝ u U-D*inner ℝ u V := by
      conv_lhs => rhs; rw [decomp]
      simp [inner_sub_right,real_inner_smul_right]
    _≤_ := by
      have x := (abs_le.mp boundU).2
      have y := (abs_le.mp boundV).1
      nlinarith [mul_le_mul_of_nonneg_left x (show 0≤1+D by linarith),
        mul_le_mul_of_nonneg_left y hd]

theorem projected_energy {d : Nat} (u S : Space d) (K : ℝ) (nonneg : 0≤K)
    (witness : ‖u‖^2≤K*|inner ℝ u S|) : ‖u‖^2≤K^2*‖S‖^2 := by
  have h : |inner ℝ u S|≤‖u‖*‖S‖ := abs_real_inner_le_norm u S
  have hp := witness.trans (mul_le_mul_of_nonneg_left h nonneg)
  by_cases zero : ‖u‖=0
  · rw [zero, zero_pow (by decide : 2 ≠ 0)]; positivity
  have hu : 0<‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero)
  have bound : ‖u‖≤K*‖S‖ := by
    apply le_of_mul_le_mul_left (a := ‖u‖) _ hu
    nlinarith
  nlinarith [mul_self_le_mul_self (norm_nonneg _) bound]

theorem orthogonal_row_mass (P : ℕ) (v : Fin P → ℝ) (unit : ∑ i,(v i)^2=1) :
    (∑ i,|v i|)^2≤P := by
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin P))
    (fun i => |v i|) (fun _ => (1:ℝ))
  simpa [sq_abs,unit] using hs

theorem directional_decoder {n d : Nat} (rows : Fin n → Finset (Space d))
    (live : ∀ i,(rows i).Nonempty) (lambda : (i : Fin n) → Space d → ℝ) (K : ℝ)
    (hK : 1≤K) (affine : ∀ i,∑ v∈rows i,lambda i v=1)
    (mass : ∀ i,∑ v∈rows i,|lambda i v|≤K)
    (u : Space d) (hu : u=∑ i,∑ v∈rows i,lambda i v • v) :
    ∃ S, feasible rows S ∧ ‖u‖^2≤K^2*‖S‖^2 := by
  -- Pad positive and negative masses to common row totals; maximize the two
  -- signed linear functionals independently as in the executable decoder.
  sorry

theorem entropy_approx (η : ℚ) (pos : 0 < η) (small : (η:ℝ)<2/Real.pi) :
    approximation (fun I => 2≤I.alphabet)
      (fun I => (2/Real.pi-η)*gamma (R I)/loss I) true := by
  -- Nesterov rounding for the homogenized rational Gram matrix, subsequent
  -- windows from directional_decoder, and the KL comparison, with finite precision.
  sorry

theorem two_binary (η : ℚ) (pos : 0 < η) (small : (η:ℝ)<2/Real.pi) :
    approximation (fun I => I.alphabet=2 ∧ (∀ a,I.q a=1/2) ∧ largest I≤2)
      (fun _ => (2/Real.pi-η)/(2*Real.log 2)) true := by
  -- For two actions every sign is a Walsh row; apply binary_bounds.
  sorry

theorem column_guarantee (A : Nat) :
    approximation (fun I => I.alphabet=A) (fun I => 1/(I.L:ℝ)) false := by
  -- Every exposed single-column vertex is realized by a total letter order.
  sorry

end WindowEntropy
