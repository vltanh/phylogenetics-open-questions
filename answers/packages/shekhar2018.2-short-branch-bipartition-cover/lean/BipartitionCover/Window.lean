module
public import BipartitionCover.Arithmetic
public import BipartitionCover.Analytic
@[expose] public section
namespace BipartitionCover

/-- The integer window has all size properties used in the lower-bound proof. -/
theorem integer_window_parameters (m : ℕ) (hm : 4096 ≤ m) :
    let r := Nat.sqrt m / 4
    16 ≤ r+1 ∧ 16*r*r ≤ m ∧ 16*r ≤ m ∧ m ≤ (r+1)^4 := by
  dsimp
  let r := Nat.sqrt m/4
  have hroot : 64 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by nlinarith)
  have hlo : 4*r ≤ Nat.sqrt m := by dsimp [r]; omega
  have hhi : Nat.sqrt m < 4*(r+1) := by dsimp [r]; omega
  have hsq := Nat.sqrt_le m
  have hsq' := Nat.lt_succ_sqrt m
  have hr : 16 ≤ r := by dsimp [r]; omega
  have hrr : 16*r*r ≤ m := by nlinarith
  have hrself : r ≤ r*r := Nat.le_mul_self r
  have hlin : 16*r ≤ m := by nlinarith
  have hup : m < 16*(r+1)^2 := by nlinarith
  have hL : 16 ≤ (r+1)^2 := by nlinarith
  have hpow : 16*(r+1)^2 ≤ (r+1)^4 := by
    have h := Nat.mul_le_mul_right ((r+1)^2) hL
    nlinarith [h]
  exact ⟨by omega, hrr, hlin, le_trans hup.le hpow⟩

/-- Interior binomial coefficients are at least the number of labels. -/
theorem interior_binomial_lower (n d : ℕ) (hd : 1 ≤ d) (hdn : d < n) :
    n ≤ n.choose d := by
  have hhalf : ∀ k : ℕ, 1 ≤ k → k ≤ n/2 → n ≤ n.choose k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro h; simp
    | succ k hk ih =>
        intro h
        exact le_trans (ih (by omega)) (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases h : d ≤ n/2
  · exact hhalf d hd h
  · have hsym := Nat.choose_symm hdn.le
    rw [← hsym]
    exact hhalf (n-d) (by omega) (by omega)

/-- Exchangeable collision plus the interior-binomial bound gives the window pair estimate. -/
theorem collision_to_window_bound {p r u m C : ℝ}
    (hm : 0 < m) (hr : 0 ≤ r) (hC : m/2 ≤ C) (hp : p ≤ u)
    (hcollision : C*r ≤ p) : r ≤ 2*u/m := by
  apply (le_div_iff₀ hm).mpr
  have h := mul_le_mul_of_nonneg_right hC hr
  nlinarith

/-- The square-root window preserves a quarter of the logarithm of the taxon parameter. -/
theorem logarithmic_window_size {m L : ℝ}
    (hm : 0 < m) (_hL : 0 < L) (hpow : m ≤ L^4) :
    Real.log m/4 ≤ Real.log L := by
  have h := Real.log_le_log hm hpow
  rw [Real.log_pow] at h
  norm_num at h
  linarith

/-- Exact central-window finite-law theorem. The hypotheses are the published star marginal
formula and the compatible exchangeable split collision bound, not the desired conclusion. -/
theorem central_window_obstruction {Ω : Type*} [Fintype Ω]
    (m : ℕ) (hm : 4096 ≤ m)
    (μ : FiniteLaw Ω) (hits : Ω → Finset (Fin (Nat.sqrt m/4+1)))
    (k : ℕ)
    (hmarg : ∀ i, missingMass μ hits i = 1-starSplit (2*m) (m+i.val))
    (hvalid : ∀ i, missingMass μ hits i ≤ 1)
    (hpair : ∀ i j, i ≠ j →
      1-missingMass μ hits i-missingMass μ hits j+jointMissingMass μ hits i j ≤
        2*windowUpper m/(m:ℝ))
    (hk : (k:ℝ)*windowUpper m ≤ Real.log (Nat.sqrt m/4+1:ℕ)/4) :
    2/3 ≤ failure μ hits k := by
  classical
  let r := Nat.sqrt m/4
  let L : ℝ := r+1
  obtain ⟨hL, hsq, hlin, hpow⟩ := integer_window_parameters m hm
  have hmR : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hchoose : (0:ℝ) < (2*m).choose m := by
    exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega)
  have hchoose1 : (1:ℝ) ≤ (2*m).choose m := by
    have hnat : 1 ≤ (2*m).choose m := Nat.succ_le_iff.mpr
      (Nat.choose_pos (show m ≤ 2*m by omega))
    exact_mod_cast hnat
  have hu0 : 0 ≤ windowUpper m := by unfold windowUpper centralScale; positivity
  have hu : windowUpper m ≤ 1/2 := by
    unfold windowUpper centralScale
    apply (div_le_iff₀ (mul_pos hmR hchoose)).mpr
    have hmul := mul_le_mul_of_nonneg_left hchoose1 hmR.le
    have hmR' : (4096:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hmarg' : ∀ i, 1-windowUpper m ≤ missingMass μ hits i ∧ missingMass μ hits i ≤ 1 := by
    intro i
    constructor
    · rw [hmarg]
      have hi : i.val ≤ r := by have := i.isLt; dsimp [r]; omega
      have hisq : 16*i.val*i.val ≤ m := by
        calc
          16*i.val*i.val = 16*(i.val*i.val) := Nat.mul_assoc _ _ _
          _ ≤ 16*(r*r) := Nat.mul_le_mul_left 16 (Nat.mul_self_le_mul_self hi)
          _ ≤ m := by simpa only [← Nat.mul_assoc] using hsq
      have h := star_split_window m i.val hm hisq
      linarith
    · exact hvalid i
  have hLreal : (16:ℝ) ≤ L := by dsimp [L,r]; exact_mod_cast hL
  have hLm : Real.log L ≤ (m:ℝ)/16 := by
    have hlog := Real.log_le_sub_one_of_pos (show 0 < L by linarith)
    have hrm : (16:ℝ)*r ≤ m := by dsimp [r]; exact_mod_cast hlin
    dsimp [L] at hlog
    nlinarith
  have hkL : (k:ℝ)*windowUpper m ≤ Real.log L/4 := by
    simpa [L,r,Nat.cast_add,Nat.cast_one] using hk
  have hconditions := logarithmic_obstruction_conditions k hLreal hu0 hu hmR hkL hLm
  apply finite_cover_obstruction μ hits k (windowUpper m) (m:ℝ) hu0 hu hmR hmarg' hpair
  · simpa [L,r] using hconditions.1
  · exact hconditions.2

end BipartitionCover
