module
public import CPExtrema.Orbit
public import CPExtrema.Ranks
public noncomputable section
namespace CPExtrema
open Filter Topology

private def lowShift (n : ℕ) : ℝ := (low n : ℝ)/2+1/4
private def highShift (n : ℕ) : ℝ := (high n : ℝ)/2-1/4

private theorem low_one : low 1 = 1 := by simp [low,support,allTrees,Tree.rank]
private theorem high_two : high 2 = 2 := by rw [show 2 = 1+1 by decide, high_recurrence 1 (by decide)]; simp [high,support,allTrees,Tree.rank]

private theorem cast_choose_two (n : ℕ) : (n.choose 2 : ℝ) = (n:ℝ)*((n:ℝ)-1)/2 := by
  rcases n with _ | n
  · norm_num
  · have h := Nat.add_one_mul_choose_eq n 1
    rw [Nat.choose_one_right] at h
    have h' : ((n:ℝ)+1)*(n:ℝ) = ((n+1).choose 2 : ℝ)*2 := by exact_mod_cast h
    push_cast
    linarith [h']

private theorem lowShift_double (n : ℕ) (hn : 1 ≤ n) : lowShift (2*n) = H (lowShift n) := by
  unfold lowShift H c
  rw [(low_recurrence n hn).1]
  push_cast
  rw [cast_choose_two]
  ring

private theorem highShift_next (n : ℕ) (hn : 1 ≤ n) : highShift (n+1) = H (highShift n) := by
  unfold highShift H c
  rw [high_recurrence n hn]
  push_cast
  rw [cast_choose_two]
  ring

private theorem lowShift_iterate (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    lowShift (2^k*n) = (H^[k]) (lowShift n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, ← lowShift_double _ (Nat.mul_pos (Nat.two_pow_pos _) hn)]
    congr 1
    rw [pow_succ]
    ring

private theorem highShift_iterate (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    highShift (n+k) = (H^[k]) (highShift n) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ← ih, ← highShift_next _ (by omega)]; rfl

private theorem lowScale_double (P : ℝ → ℝ) (hp : Function.Periodic P 1) (n : ℕ) (hn : 1 ≤ n) :
    L P (2*n) = (L P n)^2 := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold L
  push_cast
  rw [Real.logb_mul (by norm_num) hn0, Real.logb_self_eq_one (by norm_num), add_comm 1, hp,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

private theorem lowScale_iterate (P : ℝ → ℝ) (hp : Function.Periodic P 1) (n : ℕ)
    (hn : 1 ≤ n) (k : ℕ) : L P (2^k*n) = (L P n)^(2^k : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2^(k+1)*n = 2*(2^k*n) by rw [pow_succ]; ring,
      lowScale_double P hp _ (Nat.mul_pos (Nat.two_pow_pos _) hn), ih, pow_succ (2:ℕ), pow_mul]

private theorem highScale_iterate (β : ℝ) (n k : ℕ) :
    M β (n+k) = (M β n)^(2^k : ℕ) := by
  simp [M,pow_add,pow_mul]

private theorem power_normalization {b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    (b^(2^k : ℕ))^((2:ℝ)⁻¹^k) = b := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  rw [mul_inv_cancel₀ (by positivity), Real.rpow_one]

private theorem scaled_orbit {x b : ℝ} (hx : 3/4 ≤ x) (hb : 0 < b)
    (h : ∀ᶠ k : ℕ in atTop, (1/4)*b^(2^k : ℕ) ≤ (H^[k]) x ∧
      (H^[k]) x ≤ 4*b^(2^k : ℕ)) : coordinate x = b := by
  have h0 : Tendsto (fun k : ℕ => (2:ℝ)⁻¹^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have hbase (d : ℝ) (hd : 0 < d) :
      Tendsto (fun k : ℕ => (d*b^(2^k : ℕ))^((2:ℝ)⁻¹^k)) atTop (𝓝 b) := by
    have h' := ((Real.continuousAt_const_rpow (a:=d) (b:=0) hd.ne').tendsto.comp h0).mul
      (tendsto_const_nhds (x:=b))
    simp only [Real.rpow_zero, one_mul] at h'
    refine h'.congr' (Eventually.of_forall fun k => ?_)
    change d^((2:ℝ)⁻¹^k)*b = (d*b^(2^k : ℕ))^((2:ℝ)⁻¹^k)
    rw [Real.mul_rpow hd.le (by positivity), power_normalization hb.le]
  have ht := (escapeLimit x hx).1
  refine le_antisymm (le_of_tendsto_of_tendsto ht (hbase 4 (by norm_num)) ?_)
    (le_of_tendsto_of_tendsto (hbase (1/4) (by norm_num)) ht ?_)
  · filter_upwards [h] with k hk
    have hlo : 0 ≤ (H^[k]) x :=
      (show 0 ≤ (1/4)*b^(2^k : ℕ) by positivity).trans hk.1
    exact Real.rpow_le_rpow hlo hk.2 (by positivity)
  · filter_upwards [h] with k hk
    exact Real.rpow_le_rpow (by positivity) hk.1 (by positivity)

private theorem lowShift_gap_domain (n : ℕ) (hn : 1 ≤ n) :
    lowShift n = 3/4 ∨ 5/4 ≤ lowShift n := by
  by_cases h : n=1
  · left
    norm_num [lowShift,h,low_one]
  · right
    have h' : (2:ℝ) ≤ low n := by exact_mod_cast (ranks_ge_two n (by omega)).1
    unfold lowShift
    linarith

private theorem highShift_gap_domain (n : ℕ) (hn : 2 ≤ n) :
    highShift n = 3/4 ∨ 5/4 ≤ highShift n := by
  by_cases h : n=2
  · left
    norm_num [highShift,h,high_two]
  · right
    have hu : 3 ≤ high n := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      rw [show m.succ = m+1 by rfl, high_recurrence m (by omega)]
      have hchoose := Nat.choose_le_choose 2 ((ranks_ge_two m (by omega)).2)
      norm_num at hchoose
      omega
    have h' : (3:ℝ) ≤ high n := by exact_mod_cast hu
    unfold highShift
    linarith

private theorem low_coordinate (P : ℝ → ℝ) (hP : MinScale P) (n : ℕ) (hn : 1 ≤ n) :
    coordinate (lowShift n) = L P n := by
  have hx : 3/4 ≤ lowShift n := by
    rcases lowShift_gap_domain n hn with h | h <;> linarith
  have hb : 0 < L P n := by unfold L; positivity
  have hidx : Tendsto (fun k : ℕ => 2^k*n) atTop atTop :=
    tendsto_atTop_mono (fun k : ℕ => Nat.le_mul_of_pos_right _ hn)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2))
  have hlim := hP.2.comp hidx
  apply scaled_orbit hx hb
  filter_upwards [hlim.eventually (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1)),
    hlim.eventually (Iio_mem_nhds (by norm_num : (1:ℝ)<2))] with k hlo hhi
  change 1/2 < (low (2^k*n) : ℝ)/(2*L P (2^k*n)) at hlo
  change (low (2^k*n) : ℝ)/(2*L P (2^k*n)) < 2 at hhi
  have hpos : 0 < 2*L P (2^k*n) := by unfold L; positivity
  have hl := (lt_div_iff₀ hpos).mp hlo
  have hu := (div_lt_iff₀ hpos).mp hhi
  have hrank : (1:ℝ) ≤ low (2^k*n) := by
    by_cases hsmall : 2^k*n = 1
    · norm_num [hsmall,low_one]
    · have hpos := Nat.mul_pos (Nat.two_pow_pos k) hn
      have hbig : 2 ≤ 2^k*n := by omega
      have h1 := (show 1 ≤ 2 by decide).trans (ranks_ge_two _ hbig).1
      exact_mod_cast h1
  rw [← lowShift_iterate n hn k, ← lowScale_iterate P hP.1 n hn k]
  unfold lowShift
  constructor <;> linarith

private theorem high_coordinate (β : ℝ) (hβ : MaxScale β) (n : ℕ) (hn : 2 ≤ n) :
    coordinate (highShift n) = M β n := by
  have hx : 3/4 ≤ highShift n := by
    rcases highShift_gap_domain n hn with h | h <;> linarith
  have hb : 0 < β := by linarith [hβ.1]
  have hM : ∀ m : ℕ, 0 < M β m := by intro m; unfold M; positivity
  have hidx : Tendsto (fun k : ℕ => n+k) atTop atTop := tendsto_atTop_mono (f:=fun k : ℕ => k) (fun k => by omega) tendsto_id
  have hlim := hβ.2.comp hidx
  apply scaled_orbit hx (hM n)
  filter_upwards [hlim.eventually (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1)),
    hlim.eventually (Iio_mem_nhds (by norm_num : (1:ℝ)<2))] with k hlo hhi
  change 1/2 < (high (n+k) : ℝ)/(2*M β (n+k)) at hlo
  change (high (n+k) : ℝ)/(2*M β (n+k)) < 2 at hhi
  have hpos : 0 < 2*M β (n+k) := by have := hM (n+k); positivity
  have hl := (lt_div_iff₀ hpos).mp hlo
  have hu := (div_lt_iff₀ hpos).mp hhi
  have hrank : (2:ℝ) ≤ high (n+k) := by exact_mod_cast (ranks_ge_two (n+k) (by omega)).2
  rw [← highShift_iterate n (by omega) k, ← highScale_iterate β n k]
  unfold highShift
  constructor <;> linarith

/-- The minimum is obtained by rounding the published periodic scale. -/
theorem minimumFloor (P : ℝ → ℝ) (hP : MinScale P) (n : ℕ) (hn : 1≤n) :
    (low n : ℤ)=⌊2*L P n-1/2⌋ := by
  have h := roundingGap _ (lowShift_gap_domain n hn)
  rw [low_coordinate P hP n hn] at h
  unfold lowShift at h
  symm
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith [h.1,h.2]

/-- The maximum is obtained by rounding the published doubly exponential scale. -/
theorem maximumFloor (β : ℝ) (hβ : MaxScale β) (n : ℕ) (hn : 2≤n) :
    (high n : ℤ)=⌊2*M β n+1/2⌋ := by
  have h := roundingGap _ (highShift_gap_domain n hn)
  rw [high_coordinate β hβ n hn] at h
  unfold highShift at h
  symm
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith [h.1,h.2]

/-- The inverse-coordinate error yields both additive expansions. -/
theorem additiveCorrections (P : ℝ → ℝ) (β : ℝ) (hp : MinScale P) (hb : MaxScale β) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      |(low n : ℝ)-(2*L P n-1/2-c/L P n)| ≤ C/(L P n)^3 ∧
      |(high n : ℝ)-(2*M β n+1/2-c/M β n)| ≤ C/(M β n)^3 := by
  refine ⟨8, by norm_num, eventually_atTop.mpr ⟨4, fun n hn => ?_⟩⟩
  have hr := ranks_at_least_four n hn
  have hlow : (4:ℝ) ≤ low n := by exact_mod_cast hr.1
  have hhigh : (5:ℝ) ≤ high n := by exact_mod_cast hr.2
  have hl := coordinate_inverse_error (lowShift n) (by unfold lowShift; linarith)
  have hh := coordinate_inverse_error (highShift n) (by unfold highShift; linarith)
  have hL : 0 < L P n := by unfold L; positivity
  have hb' : 0 < β := by linarith [hb.1]
  have hM : 0 < M β n := by unfold M; positivity
  rw [low_coordinate P hp n (by omega)] at hl
  rw [high_coordinate β hb n (by omega)] at hh
  have hlow_rewrite : (low n : ℝ)-(2*L P n-1/2-c/L P n) =
      -(2*(L P n-lowShift n-c/(2*L P n))) := by
    unfold lowShift
    field_simp [hL.ne']
    ring
  have hhigh_rewrite : (high n : ℝ)-(2*M β n+1/2-c/M β n) =
      -(2*(M β n-highShift n-c/(2*M β n))) := by
    unfold highShift
    field_simp [hM.ne']
    ring
  constructor
  · rw [hlow_rewrite, abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) hl.1)]
    simp only [div_eq_mul_inv] at hl ⊢
    linarith [hl.2]
  · rw [hhigh_rewrite, abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) hh.1)]
    simp only [div_eq_mul_inv] at hh ⊢
    linarith [hh.2]

end CPExtrema
