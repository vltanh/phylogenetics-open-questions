module

public import InversionMoments.Projection

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset


private theorem max_error {x y a : ℝ} (hy : a ≤ y) :
    |max a x - y| ≤ |x-y| := by
  apply abs_le.mpr
  constructor
  · linarith [le_max_right a x,neg_abs_le (x-y)]
  rw [sub_le_iff_le_add]
  exact max_le (by linarith [abs_nonneg (x-y)]) (by linarith [le_abs_self (x-y)])

private theorem log_error {x y c : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |Real.log x - Real.log y| ≤ |x-y| / c := by
  have z (x y : ℝ) (a : c ≤ x) (b : c ≤ y) :
      Real.log x - Real.log y ≤ |x-y| / c := by
    have xp := hc.trans_le a
    have yp := hc.trans_le b
    rw [← Real.log_div xp.ne' yp.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos xp yp)).trans ?_
    rw [show x / y - 1 = (x-y)/y by rw [sub_div,div_self yp.ne']]
    exact (div_le_div_of_nonneg_right (le_abs_self _) yp.le).trans (div_le_div_of_nonneg_left (abs_nonneg _) hc b)
  exact abs_sub_le_iff.mpr ⟨z x y hx hy, by simpa [abs_sub_comm y x] using z y x hy hx⟩

theorem kernel_bounds (l : ℕ) (x : ℝ) : 0 ≤ kernel l x ∧ kernel l x ≤ 2 * l := by
  let S := ∑ j ∈ range l, Real.cos (((l : ℝ)-1-2*j)*x)
  have b : |S| ≤ l := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_sum (s := range l)
      (fun j _ => Real.abs_cos_le_one (((l : ℝ)-1-2*j)*x))
  change 0 ≤ l + S ∧ l + S ≤ 2*l
  constructor <;> linarith [abs_le.mp b]

theorem moment_min {L : ℕ} {eta : Fin L → ℝ} (h : ∀ i, 0 ≤ eta i) (x : ℝ) :
    Real.exp (-2 * pathHeight eta) ≤ expectedMoment x eta := by
  apply Real.exp_le_exp.mpr
  rw [neg_mul,neg_le_neg_iff]
  unfold intensity pathHeight
  rw [mul_sum]
  exact sum_le_sum fun i _ => (mul_le_mul_of_nonneg_right
    (kernel_bounds _ _).2 (h _)).trans_eq (mul_assoc _ _ _)

private theorem coordinate {L : ℕ} {eta : Fin L → ℝ} (h : ∀ i, 0 ≤ eta i)
    {c : ℝ} (hc : 0 < c) (hb : c ≤ Real.exp (-2 * pathHeight eta)) (z : ℂ) (x : ℝ) :
    |clippedLog c z - (-Real.log (expectedMoment x eta))| ≤
      ‖z - (expectedMoment x eta : ℂ)‖ / c := by
  have u := hb.trans (moment_min h x)
  have k := abs_norm_sub_norm_le z (expectedMoment x eta : ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hc.trans_le u)] at k
  rw [clippedLog,neg_sub_neg,abs_sub_comm]
  exact (log_error hc (le_max_left _ _) u).trans
    (div_le_div_of_nonneg_right ((max_error u).trans k) hc.le)

private theorem part_bound {n L : ℕ} (hn : 2*L ≤ n)
    (W V : ℕ → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : (∑ k ∈ range n, |W k - V k|) ≤ n*a) (d : ℕ) :
    |cosinePart n L d W - cosinePart n L d V| ≤ a + if d = 0 then |W 0 - V 0| / 2 else 0 := by
  have p : 0 ≤ if d = 0 then |W 0 - V 0| / 2 else 0 := by split <;> positivity
  unfold cosinePart
  split
  next hd =>
    have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    let g (k : ℕ) := (W k - V k) * Real.cos (d * angle n k)
    have s : |∑ k ∈ range n, g k| ≤ n*a := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans h)
      intro k _
      unfold g; rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    rw [← sub_div,← sum_sub_distrib]
    have key (k : ℕ) :
        (W k - W 0 / 2) * Real.cos (d * angle n k) -
        (V k - V 0 / 2) * Real.cos (d * angle n k) =
        g k - (W 0 - V 0) / 2 * Real.cos (d * angle n k) := by unfold g; ring
    simp_rw [key]
    rw [sum_sub_distrib,← mul_sum,cos_sum (show d<n by omega),sub_div]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div,abs_of_pos np,div_le_iff₀ np,mul_comm a]
      exact s
    split <;> simp [np.ne',abs_div]
  simp only [sub_self,abs_zero]
  exact add_nonneg ha p


theorem projection_error (n L : ℕ) (hn : 2*L ≤ n) (eta : Fin L → ℝ)
    (hEta : ∀ i, 0 ≤ eta i) (c : ℝ) (hc : 0 < c)
    (hFloor : c ≤ Real.exp (-2 * pathHeight eta)) (z : ℕ → ℂ)
    (a b : ℝ) (ha : 0 ≤ a)
    (hAvg : (∑ k ∈ Finset.range n, ‖z k - (expectedMoment (angle n k) eta : ℂ)‖) ≤ n*a)
    (hZero : ‖z 0 - (expectedMoment (angle n 0) eta : ℂ)‖ ≤ b) :
    (∀ j : Fin L, |max 0 (classEstimate n L (fun k => clippedLog c (z k)) j) - eta j| ≤
      (2*a + b/2)/c) ∧
    |max 0 (totalEstimate n L (fun k => clippedLog c (z k))) - ∑ j, eta j| ≤
      (2*a + b/2)/c := by
  let W := fun k => clippedLog c (z k)
  let V := logMeans n eta
  have e (k : ℕ) : |W k - V k| ≤ ‖z k - (expectedMoment (angle n k) eta : ℂ)‖/c :=
    coordinate hEta hc hFloor _ _
  have f : ∑ k ∈ range n, |W k - V k| ≤ n * (a/c) := by
    refine (sum_le_sum fun k _ => e k).trans ?_
    rw [← sum_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hAvg hc.le
  have p := part_bound hn W V (div_nonneg ha hc.le) f
  have t := (e 0).trans (div_le_div_of_nonneg_right hZero hc.le)
  have l (d : ℕ) :
      |cosinePart n L d W - cosinePart n L d V| ≤ a/c + b/c/2 := by
    refine (p d).trans (add_le_add le_rfl ?_)
    split <;> linarith [abs_nonneg (W 0 - V 0)]
  have g (d : ℕ) :
      |cosinePart n L (d+1) W - cosinePart n L (d+1) V| ≤ a/c := by
    simpa using p (d+1)
  constructor
  · intro j
    apply (max_error (hEta j)).trans
    rw [← congrFun (class_reconstruction n L hn eta) j]
    change |classEstimate n L W j - classEstimate n L V j| ≤ _
    rw [classEstimate,classEstimate,sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add (l j.val) (g (j.val+1))).trans_eq (by ring))
  apply (max_error (sum_nonneg fun i _ => hEta i)).trans
  rw [← total_reconstruction n L hn eta]
  change |totalEstimate n L W - totalEstimate n L V| ≤ _
  rw [totalEstimate,totalEstimate,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (l 0) (g 0)).trans_eq (by ring))

end InversionMoments
