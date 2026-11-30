module
public import BipartitionCover.Blockers
@[expose] public section
namespace BipartitionCover
open scoped BigOperators

/-- Exact sum over the actual balanced population schedule. -/
theorem balanced_budget_formula (r : ℕ) :
    2*balancedBudget r = 2*((2:ℝ)^r)^2-((r:ℝ)+2)*(2:ℝ)^r := by
  induction r with
  | zero => norm_num [balancedBudget]
  | succ r ih =>
    simp only [balancedBudget, pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- The balanced rate budget is quadratic, not cubic in the number of taxa. -/
theorem balanced_budget_bound (r : ℕ) : balancedBudget r ≤ ((2:ℝ)^r)^2 := by
  have h := balanced_budget_formula r
  have hp : 0 ≤ ((r:ℝ)+2)*(2:ℝ)^r := by positivity
  linarith

/-- Two protected half-blocks have total uniformization intensity at most m/16. -/
theorem balanced_hazard_small (r : ℕ) {f : ℝ} (hf : 0 ≤ f)
    (hfm : f*(2:ℝ)^r ≤ 1/32) :
    2*f*balancedBudget r ≤ (2:ℝ)^r/16 := by
  have hb := mul_le_mul_of_nonneg_left (balanced_budget_bound r) (by positivity : 0 ≤ 2*f)
  have hm := mul_le_mul_of_nonneg_right hfm (by positivity : 0 ≤ (2:ℝ)^r)
  nlinarith

/-- Markov's inequality for the actual finite merger-count law. The exponential
moment bound is the explicit standard Poisson-uniformization input. -/
theorem finite_merger_tail {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
    (J : Ω → ℕ) {m : ℝ} (hm : 0 ≤ m)
    (hmgf : (∑ x, μ.weight x * Real.exp ((J x:ℝ)*Real.log 2)) ≤ Real.exp (m/16)) :
    eventMass μ (fun x => m/2 ≤ (J x:ℝ)) ≤ Real.exp (-m/4) := by
  classical
  have hlog : (5/8:ℝ) ≤ Real.log 2 := by nlinarith [Real.log_two_gt_d9]
  have hlogmul := mul_le_mul_of_nonneg_left hlog hm
  have hpoint : ∀ x, (if m/2 ≤ (J x:ℝ) then (1:ℝ) else 0) ≤
      Real.exp (-m*Real.log 2/2) * Real.exp ((J x:ℝ)*Real.log 2) := by
    intro x
    rw [← Real.exp_add]
    split_ifs with hx
    · have hnon : 0 ≤ -m*Real.log 2/2+(J x:ℝ)*Real.log 2 := by
        nlinarith [mul_nonneg (show 0 ≤ (J x:ℝ)-m/2 by linarith) (show 0 ≤ Real.log 2 by linarith)]
      simpa using Real.exp_le_exp.mpr hnon
    · exact le_of_lt (Real.exp_pos _)
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (μ.nonneg x))
  have hmass : eventMass μ (fun x => m/2 ≤ (J x:ℝ)) ≤
      Real.exp (-m*Real.log 2/2) * (∑ x, μ.weight x * Real.exp ((J x:ℝ)*Real.log 2)) := by
    calc
      eventMass μ (fun x => m/2 ≤ (J x:ℝ)) ≤
          ∑ x, μ.weight x * (Real.exp (-m*Real.log 2/2) *
            Real.exp ((J x:ℝ)*Real.log 2)) := hs
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        ring
  calc
    eventMass μ (fun x => m/2 ≤ (J x:ℝ)) ≤
        Real.exp (-m*Real.log 2/2) * Real.exp (m/16) :=
      hmass.trans (mul_le_mul_of_nonneg_left hmgf (le_of_lt (Real.exp_pos _)))
    _ = Real.exp (-m*Real.log 2/2+m/16) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-m/4) := Real.exp_le_exp.mpr (by nlinarith)

/-- The first premature mixed clade supplies all four incompatibility witnesses. -/
theorem crossing_clade_witness {α : Type*} [DecidableEq α]
    (U A C : Finset α) (a b c d : α)
    (haA : a ∈ A) (haC : a ∈ C) (hbA : b ∈ A) (hbC : b ∉ C)
    (hcA : c ∉ A) (hcC : c ∈ C) (hdU : d ∈ U) (hdA : d ∉ A) (hdC : d ∉ C) :
    ¬CompatibleSplitSides U A C := by
  intro h
  rcases h with hdis|hAC|hCA|hU
  · exact Finset.disjoint_left.mp hdis haA haC
  · exact hbC (hAC hbA)
  · exact hcA (hCA hcC)
  · have hd : d ∈ A ∪ C := by rw [hU]; exact hdU
    exact (Finset.mem_union.mp hd).elim hdA hdC

/-- Binomial denominators increase when either lineage group grows. -/
theorem balanced_binomial_embedding (a r s : ℕ) (har : a ≤ r) (has : a ≤ s) :
    (2*a).choose a ≤ (r+s).choose r := by
  calc
    (2*a).choose a ≤ (r+a).choose a := Nat.choose_le_choose a (by omega)
    _ = (r+a).choose r := (Nat.choose_symm_add (a := r) (b := a)).symm
    _ ≤ (r+s).choose r := Nat.choose_le_choose r (by omega)

/-- Rooted monophyly, rather than an isolated block's unrooted split probability. -/
theorem balanced_monophyly_bound (a r s : ℕ) (ha : 1 ≤ a)
    (har : a ≤ r) (has : a ≤ s) (hr : r ≤ 2*a) (hs : s ≤ 2*a) :
    cladeFloor (r+s) r ≤ 32/(2:ℝ)^(2*a) := by
  have hCnat := balanced_binomial_embedding a r s har has
  have hPnat := Nat.four_pow_le_two_mul_add_one_mul_centralBinom a
  have hC : ((2*a).choose a:ℝ) ≤ ((r+s).choose r:ℝ) := by exact_mod_cast hCnat
  have hP : (2:ℝ)^(2*a) ≤ (((2*a:ℕ):ℝ)+1)*(((2*a).choose a:ℝ)) := by
    have hp : (4:ℝ)^a ≤ ((2:ℝ)*a+1)*((2*a).choose a:ℝ) := by
      exact_mod_cast hPnat
    simpa [show (4:ℝ) = 2^2 by norm_num, pow_mul, Nat.cast_mul, mul_comm] using hp
  have haR : (1:ℝ) ≤ a := by exact_mod_cast ha
  have harR : (a:ℝ) ≤ r := by exact_mod_cast har
  have hasR : (a:ℝ) ≤ s := by exact_mod_cast has
  have hrR : (r:ℝ) ≤ 2*a := by exact_mod_cast hr
  have hsR : (s:ℝ) ≤ 2*a := by exact_mod_cast hs
  have hCpos : (0:ℝ) < ((r+s).choose r:ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ r+s)
  have hr0 : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hPpos : (0:ℝ) < (2:ℝ)^(2*a) := by positivity
  have hPC : (2:ℝ)^(2*a) ≤ (2*(a:ℝ)+1)*((r+s).choose r:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ 2*(a:ℝ)+1)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hP
    exact hP.trans hh
  have hcoeff : 2*((r:ℝ)+s)*(2*(a:ℝ)+1) ≤ 32*(r:ℝ)*(r+1) := by
    have hN : (r:ℝ)+s ≤ 4*a := by linarith
    have hNm := mul_le_mul_of_nonneg_right hN
      (by positivity : 0 ≤ 2*(2*(a:ℝ)+1))
    have hrr : (a:ℝ)*(a+1) ≤ (r:ℝ)*(r+1) :=
      mul_le_mul harR (by linarith) (by linarith) (by linarith)
    nlinarith
  have hnum := mul_le_mul_of_nonneg_left hPC (by positivity : 0 ≤ 2*((r:ℝ)+s))
  have hden := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hCpos)
  unfold cladeFloor
  rw [div_le_div_iff₀ (by positivity) hPpos]
  push_cast
  nlinarith

private lemma exp_eighth_large {m : ℝ} (hm : 32 ≤ m) :
    (256:ℝ) ≤ Real.exp (m/4) := by
  have h1 : (2:ℝ) ≤ Real.exp 1 := by nlinarith [Real.add_one_le_exp (1:ℝ)]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h1 8
  have h8 : (256:ℝ) ≤ Real.exp 8 := by
    norm_num [← Real.exp_natCast_mul] at hp
    exact hp
  exact h8.trans (Real.exp_le_exp.mpr (by linarith))

/-- All three genuine escape mechanisms fit a single exponential envelope. -/
theorem balanced_escape_bounds {m : ℝ} (hm : 32 ≤ m) :
    0 < balancedEscape m ∧ balancedEscape m ≤ 2*Real.exp (-m/4) ∧
      2*Real.exp (-m/4) < 1/2 := by
  have hm0 : 0 ≤ m := by linarith
  have hbig := exp_eighth_large hm
  have hE : 0 < Real.exp (-m/4) := Real.exp_pos _
  have hid : Real.exp (m/4)*Real.exp (-m/4) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hsmall : Real.exp (-m/4) ≤ 1/256 := by
    nlinarith [mul_le_mul_of_nonneg_right hbig (le_of_lt hE)]
  have hlog : (1/2:ℝ) ≤ Real.log 2 := by nlinarith [Real.log_two_gt_d9]
  have hlogmul := mul_le_mul_of_nonneg_left hlog hm0
  have htwo : Real.exp (-m*Real.log 2) ≤ (Real.exp (-m/4))^2 := by
    have hh : Real.exp (-m*Real.log 2) ≤ Real.exp (-m/2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    convert hh using 1 <;> rw [pow_two, ← Real.exp_add] <;> congr 1 <;> ring
  have hpow : 32*Real.exp (-m*Real.log 2) ≤ Real.exp (-m/4)/2 := by
    nlinarith [mul_nonneg (show 0 ≤ Real.exp (-m/4) by positivity)
      (show 0 ≤ 1/256-Real.exp (-m/4) by linarith)]
  have hlinear : 1+m/2 ≤ Real.exp (m/2) := by
    simpa [add_comm] using Real.add_one_le_exp (m/2)
  have hthree : 2*(2*m-1) ≤ Real.exp (3*m/4) := by
    have hp := mul_le_mul hbig hlinear (by linarith : 0 ≤ 1+m/2)
      (le_of_lt (Real.exp_pos (m/4)))
    rw [← Real.exp_add] at hp
    have heq : m/4+m/2 = 3*m/4 := by ring
    rw [heq] at hp
    linarith
  have hidentity : Real.exp (3*m/4)*Real.exp (-m) = Real.exp (-m/4) := by
    rw [← Real.exp_add]; congr 1 <;> ring
  have hstem : (2*m-1)*Real.exp (-m) ≤ Real.exp (-m/4)/2 := by
    have h := mul_le_mul_of_nonneg_right hthree (le_of_lt (Real.exp_pos (-m)))
    rw [hidentity] at h
    linarith
  have hfactor : 0 ≤ 2*m-1 := by linarith
  unfold balancedEscape
  constructor
  · positivity
  constructor <;> nlinarith

/-- The exact independent-block failure probability increases with each obstruction probability. -/
theorem blocker_probability_monotone (k M : ℕ) {p q : ℝ}
    (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) :
    1-(1-q^k)^M ≤ 1-(1-p^k)^M := by
  have hpk : p^k ≤ 1 := pow_le_one₀ (hq.trans hqp) hp
  have hqk := pow_le_pow_left₀ hq hqp k
  have h := pow_le_pow_left₀ (show 0 ≤ 1-p^k by linarith)
    (show 1-p^k ≤ 1-q^k by linarith) M
  linarith

/-- The finite balanced-block product forces the displayed exponential sample lower bound. -/
theorem balanced_block_sample_bound (k M : ℕ) {m δ : ℝ}
    (hm : 32 ≤ m) (hM : 0 < M) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hfailure : 1-(1-(1-balancedEscape m)^k)^M ≤ δ) :
    Real.exp (m/4)/4 * Real.log ((M:ℝ)/(-Real.log (1-δ))) ≤ (k:ℝ) := by
  obtain ⟨he0,he,hesmall⟩ := balanced_escape_bounds hm
  have hehalf : balancedEscape m ≤ 1/2 := by linarith
  have hb := blocker_logarithmic_obstruction k M hM
    (show 0 < 1-balancedEscape m by linarith)
    (show 1-balancedEscape m < 1 by linarith) hδ0 hδ1 hfailure
  have hl := log_one_sub_lower (le_of_lt he0) hehalf
  have hk : (0:ℝ) ≤ k := by positivity
  have hcoef : -Real.log (1-balancedEscape m) ≤ 4*Real.exp (-m/4) := by linarith
  have hc := mul_le_mul_of_nonneg_left hcoef hk
  have hR : Real.log ((M:ℝ)/(-Real.log (1-δ))) ≤ (k:ℝ)*4*Real.exp (-m/4) := by
    nlinarith
  have hp := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ Real.exp (m/4)/4)
  have hid : Real.exp (m/4)*Real.exp (-m/4) = 1 := by rw [← Real.exp_add]; norm_num
  have hcancel : Real.exp (m/4)/4*((k:ℝ)*4*Real.exp (-m/4)) = (k:ℝ) := by
    calc
      _ = (k:ℝ)*(Real.exp (m/4)*Real.exp (-m/4)) := by ring
      _ = _ := by rw [hid]; ring
  rwa [hcancel] at hp

/-- A nonsharp elementary waiting-time factor used in the credited absorption floor. -/
theorem absorption_waiting_factor {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 9/4) :
    x/4 ≤ 1-Real.exp (-x) := by
  have he := Real.add_one_le_exp x
  have hid : Real.exp x*Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hp := mul_le_mul_of_nonneg_right he (le_of_lt (Real.exp_pos (-x)))
  have hneg : Real.exp (-x) ≤ 1 := by simpa using Real.exp_le_exp.mpr (show -x ≤ 0 by linarith)
  nlinarith [mul_nonneg (show 0 ≤ 3-x by linarith) (show 0 ≤ 1-Real.exp (-x) by linarith)]

/-- The standard factorial lower bound needed for the elementary absorption constant. -/
theorem factorial_third_lower (q : ℕ) : ((q:ℝ)/3)^q ≤ (q.factorial:ℝ) := by
  by_cases hq : q = 0
  · subst q; norm_num
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
  have hpiq := mul_le_mul_of_nonneg_left hq1 (by positivity : 0 ≤ 2*Real.pi)
  have hsqrt : (1:ℝ) ≤ Real.sqrt (2*Real.pi*(q:ℝ)) :=
    Real.one_le_sqrt.mpr (by nlinarith [Real.pi_gt_three])
  have hdiv : (q:ℝ)/3 ≤ (q:ℝ)/Real.exp 1 := by
    apply (div_le_div_iff₀ (by norm_num) (Real.exp_pos 1)).mpr
    exact mul_le_mul_of_nonneg_left (le_of_lt Real.exp_one_lt_three) (by positivity)
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (q:ℝ)/3) hdiv q
  have hm := mul_le_mul_of_nonneg_right hsqrt (by positivity : 0 ≤ ((q:ℝ)/Real.exp 1)^q)
  have hst := Stirling.le_factorial_stirling q
  nlinarith

/-- A scalar estimate retaining the confidence logarithm even with only two blocks. -/
theorem packing_log_absorption (M : ℕ) {n m δ : ℝ}
    (hm : 32 ≤ m) (hM : 2 ≤ M) (hn : 0 < n)
    (hpack : n ≤ 3*m*(M:ℝ)) (hδ0 : 0 < δ) (hδ1 : δ < 1/2) :
    Real.log (n/δ) ≤ 2*Real.exp (m/8) * Real.log ((M:ℝ)/(-Real.log (1-δ))) := by
  have hm0 : 0 < m := by linarith
  have hMr : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hMp : (0:ℝ) < M := by linarith
  have hc0 : 0 < -Real.log (1-δ) :=
    neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hc : -Real.log (1-δ) ≤ 2*δ := by
    have hh := log_one_sub_lower (le_of_lt hδ0) (le_of_lt hδ1)
    linarith
  have hratio : (2:ℝ) ≤ (M:ℝ)/(-Real.log (1-δ)) :=
    (le_div_iff₀ hc0).mpr (by nlinarith)
  have hR : (1/2:ℝ) ≤ Real.log ((M:ℝ)/(-Real.log (1-δ))) := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ) < 2) hratio
    nlinarith [Real.log_two_gt_d9]
  have hnratio : n/δ ≤ (6*m)*((M:ℝ)/(-Real.log (1-δ))) := by
    have h₁ := mul_le_mul_of_nonneg_right hpack (le_of_lt hc0)
    have h₂ := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 3*m*(M:ℝ))
    have hrat : n/δ ≤ (6*m*(M:ℝ))/(-Real.log (1-δ)) := by
      apply (div_le_div_iff₀ hδ0 hc0).mpr
      nlinarith
    convert hrat using 1 <;> ring
  have hlogsum : Real.log (n/δ) ≤ Real.log (6*m)+Real.log ((M:ℝ)/(-Real.log (1-δ))) := by
    have hh := Real.log_le_log (div_pos hn hδ0) hnratio
    rw [Real.log_mul (by positivity : (6*m:ℝ) ≠ 0) (ne_of_gt (div_pos hMp hc0))] at hh
    exact hh
  have hlogsmall : Real.log (6*m) ≤ m/4 := by
    have he8 : (256:ℝ) ≤ Real.exp 8 := by
      simpa using (exp_eighth_large (m := 32) (by norm_num))
    have h192 : Real.log 192 ≤ (8:ℝ) :=
      (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
    have hquot := Real.log_le_sub_one_of_pos (by positivity : 0 < m/32)
    rw [show 6*m = (192:ℝ)*(m/32) by ring,
      Real.log_mul (by norm_num) (by positivity : (m/32:ℝ) ≠ 0)]
    linarith
  have hscale : 1+m/2 ≤ 2*Real.exp (m/8) := by
    have ha : 1+m/16 ≤ Real.exp (m/16) := by
      simpa [add_comm] using Real.add_one_le_exp (m/16)
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+m/16) ha 2
    have heq : (Real.exp (m/16))^2 = Real.exp (m/8) := by
      rw [pow_two, ← Real.exp_add]; congr 1 <;> ring
    rw [heq] at hp
    nlinarith [mul_nonneg (show 0 ≤ m-32 by linarith) (le_of_lt hm0)]
  have hRpos : 0 ≤ Real.log ((M:ℝ)/(-Real.log (1-δ))) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hscale hRpos
  have hquarter := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ m/2)
  nlinarith

/-- Joint lower scale after selecting a dyadic block size. Its hypotheses are the
explicit packing/rounding facts and the actual finite independent-block failure bound. -/
theorem joint_scale_lower (k M : ℕ) {n m x δ : ℝ}
    (hm : 32 ≤ m) (hM : 2 ≤ M) (hn : 4*m ≤ n)
    (hpack : n ≤ 3*m*(M:ℝ)) (hx : x ≤ 64*m)
    (hδ0 : 0 < δ) (hδ1 : δ < 1/2)
    (hfailure : 1-(1-(1-balancedEscape m)^k)^M ≤ δ) :
    Real.exp (x/512)/8 * Real.log (n/δ) ≤ (k:ℝ) := by
  have hn0 : 0 < n := by linarith
  have hb := balanced_block_sample_bound k M hm (by omega) hδ0 (by linarith) hfailure
  have hp := packing_log_absorption M hm hM hn0 hpack hδ0 hδ1
  have heq : (Real.exp (m/8))^2 = Real.exp (m/4) := by
    rw [pow_two, ← Real.exp_add]; congr 1 <;> ring
  have hmid : Real.exp (m/8)/8*Real.log (n/δ) ≤ (k:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ Real.exp (m/8)/8)
    have hcancel : Real.exp (m/8)/8*(2*Real.exp (m/8)*
        Real.log ((M:ℝ)/(-Real.log (1-δ)))) =
        Real.exp (m/4)/4*Real.log ((M:ℝ)/(-Real.log (1-δ))) := by
      calc
        _ = (Real.exp (m/8))^2/4*Real.log ((M:ℝ)/(-Real.log (1-δ))) := by ring
        _ = _ := by rw [heq]
    rw [hcancel] at hh
    exact hh.trans hb
  have hl0 : 0 ≤ Real.log (n/δ) := Real.log_nonneg ((le_div_iff₀ hδ0).mpr (by linarith))
  have hexp : Real.exp (x/512) ≤ Real.exp (m/8) := Real.exp_le_exp.mpr (by linarith)
  have hcmp := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hexp (by norm_num)) hl0
  exact hcmp.trans hmid

/-- Combining the credited absorption cap and the branch-uniform cap gives the joint upper exponent. -/
theorem joint_scale_upper {k n f L : ℝ} (hL : 0 ≤ L)
    (hn : k ≤ 2*Real.exp (2*n)*L) (hf : k ≤ 3*Real.exp (40/f)*L) (hn0 : 0 ≤ n) :
    k ≤ 3*Real.exp (40*min n (1/f))*L := by
  by_cases h : n ≤ 1/f
  · rw [min_eq_left h]
    have he : Real.exp (2*n) ≤ Real.exp (40*n) := Real.exp_le_exp.mpr (by linarith)
    have hc : 2*Real.exp (2*n) ≤ 3*Real.exp (40*n) := by nlinarith [Real.exp_pos (40*n)]
    exact hn.trans (mul_le_mul_of_nonneg_right hc hL)
  · rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
    simpa [div_eq_mul_inv] using hf

end BipartitionCover
