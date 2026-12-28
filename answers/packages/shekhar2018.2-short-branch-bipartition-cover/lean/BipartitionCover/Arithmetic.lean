module
public import BipartitionCover.Defs
@[expose] public section
namespace BipartitionCover
open scoped BigOperators

lemma denominator_pos {n a : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    0 < denominator n a := by
  unfold denominator
  have hc : 0 < (n.choose a:ℝ) := by exact_mod_cast Nat.choose_pos han
  have ha' : 0 < (a:ℝ) := by exact_mod_cast (show 0<a by omega)
  positivity

lemma denominator_difference {n a : ℕ} (ha : a ≤ n) :
    denominator n (a+1)-denominator n a =
      (n.choose a:ℝ)*(((n:ℝ)-a)*(a+2)-(a:ℝ)*(a+1)) := by
  have h := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq n a)
  push_cast at h
  rw [Nat.cast_sub ha] at h
  have h' := congrArg (fun z : ℝ => z*((a:ℝ)+2)) h
  unfold denominator
  push_cast
  nlinarith [h']

lemma denominator_increases {n a : ℕ} (ha : a ≤ n/2) :
    denominator n a ≤ denominator n (a+1) := by
  have han : a ≤ n := by omega
  rw [← sub_nonneg, denominator_difference han]
  apply mul_nonneg (by positivity)
  have hh : (2:ℝ)*a ≤ n := by exact_mod_cast (show 2*a ≤ n by omega)
  have h := mul_nonneg (sub_nonneg.mpr hh) (show (0:ℝ) ≤ a+2 by positivity)
  nlinarith

lemma denominator_decreases {n a : ℕ} (hlo : n/2+1 ≤ a) (ha : a ≤ n) :
    denominator n (a+1) ≤ denominator n a := by
  have hh : (n:ℝ)+1 ≤ 2*a := by exact_mod_cast (show n+1 ≤ 2*a by omega)
  have hd : ((n:ℝ)-a)*(a+2)-(a:ℝ)*(a+1) ≤ 0 := by
    have h := mul_nonneg (show (0:ℝ) ≤ 2*a-n-1 by linarith)
      (show (0:ℝ) ≤ a+2 by positivity)
    nlinarith
  have h := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ n.choose a by positivity) hd
  rw [← denominator_difference ha] at h
  linarith

lemma denominator_to_peak {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n/2+1) :
    denominator n a ≤ denominator n b := by
  revert hb
  induction b, hab using Nat.le_induction with
  | base => intro hb; rfl
  | succ b hab ih =>
      intro hb
      exact le_trans (ih (by omega)) (denominator_increases (by omega))

lemma denominator_from_peak {n a : ℕ} (hlo : n/2+1 ≤ a) (ha : a ≤ n) :
    denominator n a ≤ denominator n (n/2+1) := by
  revert ha
  induction a, hlo using Nat.le_induction with
  | base => intro ha; rfl
  | succ a ha ih =>
      intro han
      exact le_trans (denominator_decreases ha (by omega)) (ih (by omega))

/-- The precise minimum of the established clade probabilities (paper Lemma 1). -/
theorem clade_floor_minimum {n a : ℕ} (hn : 4 ≤ n) (ha : 1 ≤ a) (han : a < n) :
    universalFloor n ≤ cladeFloor n a := by
  have hp : n/2+1 ≤ n := by omega
  have hd : denominator n a ≤ denominator n (n/2+1) := by
    by_cases h : a ≤ n/2+1
    · exact denominator_to_peak h le_rfl
    · exact denominator_from_peak (by omega) (by omega)
  have hda := denominator_pos ha han.le
  have hdp := denominator_pos (show 1 ≤ n/2+1 by omega) hp
  change 2*(n:ℝ)/denominator n (n/2+1) ≤ 2*(n:ℝ)/denominator n a
  exact (div_le_div_iff₀ hdp hda).mpr
    (mul_le_mul_of_nonneg_left hd (by positivity))

/-- Closed form for even taxon counts. -/
theorem universal_floor_even (m : ℕ) (hm : 2 ≤ m) :
    universalFloor (2*m) = 4 / (((m:ℝ)+2)*((2*m).choose m:ℝ)) := by
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hc : ((2*m).choose m:ℝ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (show m ≤ 2*m by omega)
  have hc' : ((2*m).choose (m+1):ℝ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (show m+1 ≤ 2*m by omega)
  have h := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq (2*m) m)
  have hnat : 2*m-m=m := by omega
  simp only [hnat, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  unfold universalFloor cladeFloor
  have hhalf : 2*m/2=m := by omega
  rw [hhalf]
  push_cast
  field_simp [hc, hc', hm0]
  nlinarith [congrArg (fun z : ℝ => z*((m:ℝ)+2)) h]

/-- Closed form for odd taxon counts. -/
theorem universal_floor_odd (m : ℕ) (hm : 2 ≤ m) :
    universalFloor (2*m+1) = 2 / (((m:ℝ)+2)*((2*m).choose m:ℝ)) := by
  have hc : ((2*m).choose m:ℝ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (show m ≤ 2*m by omega)
  have hc' : ((2*m+1).choose (m+1):ℝ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (show m+1 ≤ 2*m+1 by omega)
  have h := congrArg (fun z : ℕ => (z:ℝ)) (Nat.add_one_mul_choose_eq (2*m) m)
  push_cast at h
  unfold universalFloor cladeFloor
  have hhalf : (2*m+1)/2=m := by omega
  rw [hhalf]
  push_cast
  field_simp [hc, hc']
  nlinarith [congrArg (fun z : ℝ => z*((m:ℝ)+2)) h]

/-- Sharper central-split bound needed for the confidence constant in Section 4. -/
theorem central_split_upper (m : ℕ) (hm : 2 ≤ m) :
    2*starSplit (2*m) m ≤ windowUpper m := by
  have hmR : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmne : (m:ℝ) ≠ 0 := ne_of_gt hmR
  have hC : (0:ℝ) < (2*m).choose m := by
    exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega)
  have hCne : ((2*m).choose m:ℝ) ≠ 0 := ne_of_gt hC
  have hclade : cladeFloor (2*m) m = 4/(((m:ℝ)+1)*((2*m).choose m:ℝ)) := by
    unfold cladeFloor
    push_cast
    field_simp [hmne,hCne]
    <;> ring
  have hdiff : 2*m-m=m := by omega
  have hsub : 0 ≤ 2/((((2*m:ℕ):ℝ)-1)*((2*m).choose m:ℝ)) := by
    have hmR' : (2:ℝ) ≤ m := by exact_mod_cast hm
    have hden : 0 < (((2*m:ℕ):ℝ)-1) := by push_cast; linarith
    positivity
  have hmono : 8/(((m:ℝ)+1)*((2*m).choose m:ℝ)) ≤ 8/centralScale m := by
    unfold centralScale
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  have hupper : starSplit (2*m) m ≤ 8/centralScale m := by
    unfold starSplit
    rw [hdiff,hclade]
    have hadd : 4/(((m:ℝ)+1)*((2*m).choose m:ℝ)) +
        4/(((m:ℝ)+1)*((2*m).choose m:ℝ)) =
        8/(((m:ℝ)+1)*((2*m).choose m:ℝ)) := by ring
    rw [hadd]
    exact le_trans (sub_le_self _ hsub) hmono
  calc
    2 * starSplit (2*m) m ≤ 2 * (8 / centralScale m) :=
      mul_le_mul_of_nonneg_left hupper (by norm_num)
    _ = windowUpper m := by unfold windowUpper; ring

/-- A polynomial certificate for the induction on central binomial coefficients. -/
theorem window_step_polynomial (m s : ℝ) :
    (m-s)*(m-2*s^2)-(m+s+1)*(m-2*(s+1)^2) =
      4*s^3+6*s^2+2*s*m+6*s+m+2 := by ring

/-- Bernoulli-strength bound derived directly from the exact binomial recurrence. -/
theorem central_binomial_window (m s : ℕ) (hm : 0 < m) (hs : s ≤ m) :
    (1-2*(s:ℝ)^2/m)*((2*m).choose m:ℝ) ≤ ((2*m).choose (m+s):ℝ) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hmne : (m:ℝ) ≠ 0 := ne_of_gt hmR
  induction s with
  | zero => simp
  | succ s ih =>
      have hsm : s ≤ m := by omega
      have hprev := ih hsm
      have hr := congrArg (fun z : ℕ => (z:ℝ))
        (Nat.choose_succ_right_eq (2*m) (m+s))
      have hdiff : 2*m-(m+s)=m-s := by omega
      rw [hdiff] at hr
      push_cast at hr
      rw [Nat.cast_sub hsm] at hr
      have hmult := mul_le_mul_of_nonneg_left hprev
        (sub_nonneg.mpr (show (s:ℝ) ≤ m by exact_mod_cast hsm))
      have hc0 : (0:ℝ) ≤ (2*m).choose m := by positivity
      have hpoly := window_step_polynomial (m:ℝ) (s:ℝ)
      have hpos : 0 ≤ 4*(s:ℝ)^3+6*(s:ℝ)^2+2*(s:ℝ)*m+6*s+m+2 := by positivity
      have hc : 0 ≤ ((m:ℝ)-s)*(1-2*(s:ℝ)^2/m) -
          ((m:ℝ)+s+1)*(1-2*((s:ℝ)+1)^2/m) := by
        apply (mul_nonneg_iff_of_pos_left hmR).mp
        field_simp [hmne]
        nlinarith [hpoly, hpos]
      have hbound := mul_nonneg hc hc0
      have hden : 0 < (m:ℝ)+s+1 := by positivity
      have hidx : m+(s+1)=m+s+1 := by omega
      rw [hidx]
      push_cast
      apply (mul_le_mul_iff_of_pos_left hden).mp
      nlinarith [hr, hmult, hbound]

/-- The window width used in the paper keeps at least seven eighths of the central coefficient. -/
theorem central_seven_eighths (m s : ℕ) (hm : 0 < m) (hs : s ≤ m)
    (hsmall : 16*s*s ≤ m) :
    (7/8:ℝ)*((2*m).choose m:ℝ) ≤ ((2*m).choose (m+s):ℝ) := by
  have h := central_binomial_window m s hm hs
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hx : (16:ℝ)*(s:ℝ)^2 ≤ m := by
    have hcast : (16:ℝ)*s*s ≤ m := by exact_mod_cast hsmall
    simpa [pow_two, mul_assoc] using hcast
  have hcoef : (7/8:ℝ) ≤ 1-2*(s:ℝ)^2/m := by
    have hd : 2*(s:ℝ)^2/m ≤ (1/8:ℝ) :=
      (div_le_iff₀ hmR).mpr (by nlinarith [hx])
    linarith
  exact le_trans (mul_le_mul_of_nonneg_right hcoef (by positivity)) h

/-- Scalar part of the star split upper estimate; all denominators are positive. -/
theorem split_window_scalar {m a b C D : ℝ}
    (hm : 0 < m) (ha : m ≤ a) (hb : 3*m/4 ≤ b)
    (hC : 0 < C) (hD : (7/8)*C ≤ D) :
    4*m/(a*(a+1)*D)+4*m/(b*(b+1)*D) ≤ 16/(m*C) := by
  have ha0 : 0 < a := lt_of_lt_of_le hm ha
  have hb0 : 0 < b := by linarith
  have hD0 : 0 < D := by linarith
  have hfirst : 4*m/(a*(a+1)*D) ≤ 4/(m*D) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hprod := mul_self_le_mul_self (le_of_lt hm) ha
    have hscaled := mul_le_mul_of_nonneg_right hprod hD0.le
    have hpos := mul_nonneg ha0.le hD0.le
    nlinarith [hscaled, hpos]
  have hsecond : 4*m/(b*(b+1)*D) ≤ 64/(9*m*D) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hprod := mul_self_le_mul_self (show 0 ≤ 3*m/4 by positivity) hb
    have hpos := mul_nonneg (show 0 ≤ b by positivity) (show 0 ≤ D by positivity)
    have hscaled := mul_le_mul_of_nonneg_right hprod hD0.le
    nlinarith [hscaled, hpos]
  have hsum : 4/(m*D)+64/(9*m*D) ≤ 16/(m*C) := by
    have heq : 4/(m*D)+64/(9*m*D) = 100/(9*m*D) := by
      field_simp
      <;> ring
    rw [heq]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hscaled := mul_le_mul_of_nonneg_left hD (show 0 ≤ 144*m by positivity)
    nlinarith [hscaled, mul_pos hm hC]
  exact le_trans (add_le_add hfirst hsecond) hsum

/-- Literal star split probabilities throughout the central window (paper Lemma 4). -/
theorem star_split_window (m s : ℕ) (hm : 4096 ≤ m) (hsmall : 16*s*s ≤ m) :
    starSplit (2*m) (m+s) ≤ windowUpper m := by
  have hm0 : 0 < m := by omega
  have hsprod : s ≤ s*s := Nat.le_mul_self s
  have hs4 : 4*s ≤ m := by nlinarith
  have hsm : s ≤ m := by omega
  have hdiff : 2*m-(m+s)=m-s := by omega
  have hsym : (2*m).choose (m-s) = (2*m).choose (m+s) := by
    simpa [hdiff] using Nat.choose_symm (show m+s ≤ 2*m by omega)
  have hC : (0:ℝ) < (2*m).choose m := by
    exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega)
  have hD := central_seven_eighths m s hm0 hsm hsmall
  have hmR : (0:ℝ) < m := by exact_mod_cast hm0
  have haR : (m:ℝ) ≤ (m+s:ℕ) := by exact_mod_cast (Nat.le_add_right m s)
  have hbR : 3*(m:ℝ)/4 ≤ (m-s:ℕ) := by
    rw [Nat.cast_sub hsm]
    have h : (4:ℝ)*s ≤ m := by exact_mod_cast hs4
    linarith
  have hscalar := split_window_scalar hmR haR hbR hC hD
  push_cast at hscalar
  simp only [Nat.cast_sub hsm] at hscalar
  unfold starSplit cladeFloor windowUpper centralScale
  rw [hdiff, hsym]
  push_cast
  simp only [Nat.cast_sub hsm]
  have hc0 : 0 ≤ 2 / (((2:ℝ)*m-1)*((2*m).choose (m+s):ℝ)) := by
    have hchoose : (0:ℝ) < (2*m).choose (m+s) := by
      exact_mod_cast Nat.choose_pos (show m+s ≤ 2*m by omega)
    have hmR' : (4096:ℝ) ≤ m := by exact_mod_cast hm
    have hden : 0 < (2:ℝ)*m-1 := by linarith
    positivity
  convert le_trans (sub_le_self _ hc0) hscalar using 1 <;> ring

end BipartitionCover
