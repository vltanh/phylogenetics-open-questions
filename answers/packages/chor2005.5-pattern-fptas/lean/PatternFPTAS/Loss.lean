import PatternFPTAS.Algorithm
noncomputable section
open scoped BigOperators
namespace PatternFPTAS

lemma bucket_log_bounds (ha : 0 < a) (ha1 : a ≤ 1)
    (hx0 : a^B ≤ x) (hx1 : x ≤ 1) :
    -Real.log x ≤ -(bucket B a x : ℝ)*Real.log a ∧
    -(bucket B a x : ℝ)*Real.log a ≤ -Real.log x-Real.log a := by
  have hxpos : 0 < x := (pow_pos ha _).trans_le hx0
  rcases bucket_bracket ha ha1 hx0 hx1 with ⟨hlo,hhi⟩
  have h1 := Real.log_le_log (pow_pos ha _) hhi
  have h2 := Real.log_le_log (mul_pos ha hxpos) hlo
  rw [Real.log_pow] at h1
  rw [Real.log_mul (ne_of_gt ha) (ne_of_gt hxpos),Real.log_pow] at h2
  constructor <;> linarith

-- TARGET weighted_bin_score
/-- Rounding the root probabilities reduces comparison to an integer dot product. -/
theorem weighted_bin_score (hH : 2 ≤ H) (t : Tree k r) (c : Fin k → ℕ) (p : Cfg t)
    (hp : ∀ j, (base H)^B ≤ site t p j ∧ site t p j ≤ 1) :
    loss t c p ≤ (-Real.log (base H))*(score H B t c p : ℝ) ∧
    (-Real.log (base H))*(score H B t c p : ℝ) ≤
      loss t c p+(mass c : ℝ)*(-Real.log (base H)) := by
  have ha := base_bounds hH
  have hh : ∀ j, -Real.log (site t p j) ≤
      -(bucket B (base H) (site t p j) : ℝ)*Real.log (base H) ∧
      -(bucket B (base H) (site t p j) : ℝ)*Real.log (base H) ≤
        -Real.log (site t p j)-Real.log (base H) :=
    fun j => bucket_log_bounds ha.1 ha.2.le (hp j).1 (hp j).2
  have heq : (-Real.log (base H))*(score H B t c p : ℝ) =
      ∑ j, (c j : ℝ)*(-(bucket B (base H) (site t p j) : ℝ)*Real.log (base H)) := by
    simp only [score,Nat.cast_sum,Nat.cast_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  constructor
  · rw [heq]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hh j).1 (Nat.cast_nonneg _))
  · rw [heq]
    calc
      (∑ j, (c j : ℝ)*(-(bucket B (base H) (site t p j) : ℝ)*Real.log (base H)))
          ≤ ∑ j, (c j : ℝ)*(-Real.log (site t p j)-Real.log (base H)) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hh j).2 (Nat.cast_nonneg _))
      _ = loss t c p+(mass c : ℝ)*(-Real.log (base H)) := by
        simp only [loss,mass,Nat.cast_sum,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,mul_neg]
        rw [sub_eq_add_neg]

-- TARGET winner_loss_bound
theorem winner_loss_bound (hr : 0 < r) (hH : 2 ≤ H) (t : Tree k r)
    (c : Fin k → ℕ) (p : Cfg t) (hp : p ∈ table H (binDepth r H (edges t)) t) :
    loss t c (winner H (binDepth r H (edges t)) t c) ≤
      loss t c p+(mass c : ℝ)*(-Real.log (base H)) := by
  let B := binDepth r H (edges t)
  have hw := winner_spec (B:=B) hH t c
  have hwp := table_feasible _ _ hw.1
  have hpp := table_feasible _ _ hp
  have ha := base_bounds hH
  have hLogNonneg : 0 ≤ -Real.log (base H) := neg_nonneg.mpr (Real.log_nonpos ha.1.le ha.2.le)
  calc
    loss t c (winner H B t c) ≤
        (-Real.log (base H))*(score H B t c (winner H B t c) : ℝ) :=
      (weighted_bin_score hH t c _ (grid_site_range hr hH t _ hwp le_rfl)).1
    _ ≤ (-Real.log (base H))*(score H B t c p : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hw.2 p hp) hLogNonneg
    _ ≤ loss t c p+(mass c : ℝ)*(-Real.log (base H)) :=
      (weighted_bin_score hH t c p (grid_site_range hr hH t _ hpp le_rfl)).2

lemma loss_of_site_domination (t : Tree k r) (c : Fin k → ℕ)
    (p q : Cfg t) (hp : positive t p) (hd : 0 < d)
    (h : ∀ j, d*site t p j ≤ site t q j) :
    loss t c q ≤ loss t c p-(mass c : ℝ)*Real.log d := by
  have hh : ∀ j, -Real.log (site t q j) ≤ -Real.log (site t p j)-Real.log d := by
    intro j
    have hl := Real.log_le_log (mul_pos hd (hp j)) (h j)
    rw [Real.log_mul (ne_of_gt hd) (ne_of_gt (hp j))] at hl
    linarith
  calc
    loss t c q ≤ ∑ j, (c j : ℝ)*(-Real.log (site t p j)-Real.log d) :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hh j) (Nat.cast_nonneg _))
    _ = loss t c p-(mass c : ℝ)*Real.log d := by
      simp only [loss,mass,Nat.cast_sum,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]

-- TARGET additive_guarantee
theorem additive_guarantee (hr : 0 < r) (hH : 2 ≤ H) (t : Tree k r)
    (c : Fin k → ℕ) (p : Cfg t) (hp : admissible t p) (hpp : positive t p) :
    loss t c (winner H (binDepth r H (edges t)) t c) ≤ loss t c p+
      (mass c : ℝ)*(-(2*(edges t : ℝ))*Real.log (1-eta H)
        -((forks t : ℝ)+1)*Real.log (base H)) := by
  rcases continuous_coverage hr hH t p hp with ⟨q,hq,Dq⟩
  have he := eta_bounds hH
  have ha := base_bounds hH
  have hd : 0 < (1-eta H)^(2*edges t)*(base H)^(forks t) := by
    apply mul_pos <;> apply pow_pos <;> linarith
  have hc := loss_of_site_domination t c p q hpp hd Dq
  have hw := winner_loss_bound hr hH t c q hq
  have hlog : Real.log ((1-eta H)^(2*edges t)*(base H)^(forks t)) =
      (2*(edges t : ℝ))*Real.log (1-eta H)+(forks t : ℝ)*Real.log (base H) := by
    have hs : 0 < 1-eta H := by linarith [he.2]
    rw [Real.log_mul (pow_ne_zero _ hs.ne') (pow_ne_zero _ ha.1.ne'),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hlog] at hc
  push_cast
  push_cast at hc
  nlinarith

-- TARGET baseline_loss
theorem baseline_loss (hr : 2 ≤ r) (t : Tree k r) (c : Fin k → ℕ)
    (p : Cfg t) (hp : admissible t p) (hpp : positive t p) :
    (mass c : ℝ)/2 ≤ loss t c p := by
  have hr0 : 0 < r := by omega
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
  have hhalf : (1/2 : ℝ) ≤ Real.log (r : ℝ) := by
    have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by exact_mod_cast hr : (2 : ℝ) ≤ r)
    norm_num at h2
    linarith
  have hsite : ∀ j, (1/2 : ℝ) ≤ -Real.log (site t p j) := by
    intro j
    have hl := Real.log_le_log (hpp j) (site_upper hr0 t p hp j)
    rw [one_div,Real.log_inv] at hl
    linarith
  calc
    (mass c : ℝ)/2 = ∑ j, (c j : ℝ)*(1/2 : ℝ) := by
      simp only [mass,Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul,one_mul]
    _ ≤ loss t c p :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hsite j) (Nat.cast_nonneg _))

lemma log_error_bound (hH : 2 ≤ H) (t : Tree k r) :
    -(2*(edges t : ℝ))*Real.log (1-eta H)-((forks t : ℝ)+1)*Real.log (base H)
      ≤ (5*(edges t : ℝ)+1)/H := by
  rcases eta_bounds hH with ⟨he,he1⟩
  have ht : 0 < 1-eta H := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at hlog
  have hinv : (1-eta H)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ ht).2 (by linarith)
  have hid : (1-eta H)⁻¹*(1-eta H) = 1 := inv_mul_cancel₀ (ne_of_gt ht)
  have hm := mul_le_mul_of_nonneg_right hinv he.le
  have hs : -Real.log (1-eta H) ≤ 2*eta H := by nlinarith
  have hb := Real.log_le_sub_one_of_pos (show 0 < 1+eta H by linarith)
  have hbase : -Real.log (base H) ≤ eta H := by
    simpa [base,one_div,Real.log_inv] using hb
  have hI : (forks t : ℝ) ≤ edges t := by exact_mod_cast forks_le_edges t
  have hM1 := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 2*edges t by positivity)
  have hM2 := mul_le_mul_of_nonneg_left hbase (show (0 : ℝ) ≤ (forks t : ℝ)+1 by positivity)
  have hM3 := mul_le_mul_of_nonneg_right hI he.le
  calc
    _ ≤ 4*(edges t : ℝ)*eta H+((forks t : ℝ)+1)*eta H := by nlinarith only [hM1,hM2]
    _ ≤ (5*(edges t : ℝ)+1)*eta H := by nlinarith only [hM3]
    _ = _ := by rw [eta,mul_one_div]

-- TARGET fptas_guarantee
/-- Universal comparison with every positive continuous parameter assignment.
The explicit integer H is chosen by the caller as ceil(12(E+1)/epsilon). -/
theorem fptas_guarantee {H : ℕ} (hr : 2 ≤ r) (hH : 2 ≤ H) (hε : 0 ≤ ε)
    (t : Tree k r) (c : Fin k → ℕ)
    (hprecision : 12*((edges t : ℝ)+1) ≤ ε*H)
    (p : Cfg t) (hp : admissible t p) (hpp : positive t p) :
    admissible t (winner H (binDepth r H (edges t)) t c) ∧
    positive t (winner H (binDepth r H (edges t)) t c) ∧
    loss t c (winner H (binDepth r H (edges t)) t c) ≤ (1+ε)*loss t c p := by
  have hr0 : 0 < r := by omega
  have hw := winner_spec (B:=binDepth r H (edges t)) hH t c
  have hgrid := table_feasible _ _ hw.1
  refine ⟨grid_admissible hH _ _ hgrid,grid_positive hr0 hH _ _ hgrid,?_⟩
  have hadd := additive_guarantee hr0 hH t c p hp hpp
  have herr := log_error_bound hH t
  have hbase := baseline_loss hr t c p hp hpp
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hsmall : (5*(edges t : ℝ)+1)/H ≤ ε/2 := by
    apply (div_le_iff₀ hH0).2
    nlinarith [show (0 : ℝ) ≤ edges t by positivity]
  have hbudget := mul_le_mul_of_nonneg_left (herr.trans hsmall)
    (show (0 : ℝ) ≤ mass c by positivity)
  have hrelative := mul_le_mul_of_nonneg_left hbase hε
  nlinarith

end PatternFPTAS
