module
public import ClockRegions.Long
public import ClockRegions.Control
public import ClockRegions.Region
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions
open Finset Filter Topology
open scoped Classical

theorem clip_bound (e z b : ℝ) (he : 0 < e) (hb : 0 < b ∧ b ≤ 1/2)
    (near : |z-b| ≤ e) :
    0 < clipped e z ∧ clipped e z ≤ 1/2 ∧ |clipped e z - b| ≤ e := by
  unfold clipped
  obtain ⟨lo,hi⟩ := abs_le.mp near
  refine ⟨by positivity, min_le_left _ _, abs_le.mpr ⟨?_,?_⟩⟩
  · rw [le_sub_iff_add_le]
    exact le_min (by linarith [hb.2]) (le_max_of_le_right (by linarith))
  · rw [sub_le_iff_le_add]
    exact min_le_of_right_le (max_le (min_le_of_right_le (by linarith [hb.1])) (by linarith))

theorem shift (b c d : ℝ) (hd : 0 ≤ d) :
    |matchProbability b d - matchProbability c d| ≤ |b-c| := by
  have pos := Real.exp_pos (-d)
  have le : Real.exp (-d) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have eq : matchProbability b d - matchProbability c d =
      (b-c)*(1-Real.exp (-d)) := by unfold matchProbability; ring
  rw [eq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1-Real.exp (-d))]
  exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)

theorem include_true {P : Type} (a Y : P → ℝ) (r L R b c e : ℝ)
    (lo : 0 < L) (rate : r ∈ Set.Icc L R) (nn : ∀ i, 0 ≤ a i)
    (close : |b-c| ≤ e) (fit : ∀ i, |Y i - matchProbability b (r * a i)| ≤ e) :
    limited L R c e Y a := by
  refine ⟨r, rate, fun i => ?_⟩
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (fit i)
    ((shift b c _ (mul_nonneg (lo.le.trans rate.1) (nn i))).trans close))

theorem narrow {P : Type} (a c Y : P → ℝ) (L R b e : ℝ)
    (lo : 0 < L) (hb : 0 < b ∧ b ≤ 1/2) (he : 0 < e)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) 1)
    (xa : ∃ i, a i = 1) (xc : ∃ i, c i = 1)
    (f : limited L R b e Y a) (g : limited L R b e Y c) :
    ∀ i, |a i - c i| ≤ 16 * Real.exp R * e / L := by
  obtain ⟨r,hr,hf⟩ := f
  obtain ⟨s,hs,hg⟩ := g
  have near (i : P) : |r*a i - s*c i| ≤ 8 * Real.exp R * e := by
    have one := entry_control b R (r*a i) (s*c i) (4*e) ⟨hb.1,by linarith [hb.2]⟩
      ((mul_le_of_le_one_right (lo.le.trans hr.1) (ha i).2).trans hr.2)
      ((mul_le_of_le_one_right (lo.le.trans hs.1) (hc i).2).trans hs.2)
      ((abs_sub_le _ (Y i) _).trans (by rw [abs_sub_comm _ (Y i)]; linarith [hf i,hg i]))
    apply one.trans
    rw [div_le_iff₀ (by linarith [hb.2] : 0 < 1-b)]
    nlinarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-b by linarith [hb.2])
      (show 0 ≤ Real.exp R * e by positivity)]
  intro i
  convert (age_control a c r s L _ lo hr.1 hs.1 ha hc xa xc near).2 i using 1
  ring


variable {X I : Type} [Fintype X] [Fintype I]

theorem chebyshev (p Y : X → ℝ) (μ e v : ℝ) (hp : law p) (he : 0 < e)
    (momentBound : (∑ x, p x * (Y x - μ)^2) ≤ v) :
    eventMass p (fun x => e < |Y x - μ|) ≤ v / e^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos he),eventMass,sum_filter,sum_mul]
  apply le_trans _ momentBound
  apply sum_le_sum
  intro x _
  split
  · next h =>
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_abs (Y x-μ)]) (hp.1 x)
  · rw [zero_mul]
    exact mul_nonneg (hp.1 x) (sq_nonneg _)

theorem simultaneous (p : X → ℝ) (Y : X → I → ℝ) (μ : I → ℝ) (e v : ℝ)
    (hp : law p) (he : 0 < e)
    (momentBound : ∀ i, (∑ x, p x * (Y x i - μ i)^2) ≤ v) :
    eventMass p (fun x => ¬ empiricalGood Y μ e x) ≤ Fintype.card I * (v / e^2) := by
  have eq : (fun x => ¬ empiricalGood Y μ e x) = (fun x => ∃ i, e < |Y x i - μ i|) := by
    ext
    simp [empiricalGood]
  rw [eq]
  exact finite_union p hp (fun i x => e < |Y x i - μ i|) _
    (fun i => chebyshev p _ _ _ _ hp he (momentBound i))

theorem bernoulli_variance (p : X → ℝ) (Y : I → X → ℝ) (μ : ℝ)
    (hp : law p) (binary : ∀ i x, Y i x = 0 ∨ Y i x = 1)
    (freq : ∀ i, (∑ x, p x * Y i x) = μ)
    (uncorrelated : ∀ i j, i ≠ j → (∑ x, p x * ((Y i x - μ)*(Y j x - μ))) = 0)
    (size : 0 < Fintype.card I) :
    (∑ x, p x * ((∑ i, Y i x) / Fintype.card I - μ)^2) ≤ 1/(4 * Fintype.card I) := by
  let n := (Fintype.card I : ℝ)
  have pos : 0 < n := by unfold n; positivity
  have diag (i : I) : (∑ x, p x * ((Y i x - μ)*(Y i x - μ))) = μ-μ^2 := by
    have eq (x : X) : p x * ((Y i x - μ)*(Y i x - μ)) =
        (1-2*μ)*(p x*Y i x)+μ^2*p x := by
      rcases binary i x with h|h <;> rw [h] <;> ring
    simp only [eq,sum_add_distrib,← mul_sum, freq, hp.2]
    ring
  have total : (∑ x, p x * (∑ i, (Y i x-μ))^2) = n*(μ-μ^2) := by
    simp only [sq (∑ i, _), mul_sum, sum_mul]
    rw [sum_comm]
    have row (i : I) :
        (∑ x, ∑ j, p x * ((Y j x - μ)*(Y i x - μ))) = μ - μ^2 := by
      rw [sum_comm, sum_eq_single i]
      · exact diag i
      · exact fun j _ hj => uncorrelated j i hj
      · simp
    simp only [row,sum_const,card_univ,nsmul_eq_mul,n]
  have eq (x : X) : p x * ((∑ i, Y i x) / n - μ)^2 =
      p x * (∑ i, (Y i x-μ))^2 / n^2 := by
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    change _ = p x * ((∑ i, Y i x) - n * μ)^2 / n^2
    field_simp
  change (∑ x, p x * ((∑ i, Y i x) / n - μ)^2) ≤ 1/(4*n)
  simp only [eq, ← sum_div, total]
  field_simp
  nlinarith [sq_nonneg (2*μ-1)]


theorem uniform_collision (size : 0 < Fintype.card I) :
    (∑ _i : I, ((1:ℝ) / Fintype.card I)^2) = 1 / Fintype.card I := by
  rw [sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem long_coverage (p : X → ℝ) (Y : X → Option I → ℝ) (a : I → ℝ)
    (r L R b e v : ℝ) (hp : law p) (he : 0 < e)
    (lo : 0 < L) (rate : r ∈ Set.Icc L R) (nn : ∀ i, 0 ≤ a i)
    (hb : 0 < b ∧ b ≤ 1/2)
    (mom : ∀ i : Option I, (∑ x, p x * (Y x i -
      i.elim b (fun k => matchProbability b (r * a k)))^2) ≤ v) :
    eventMass p (fun x => ¬ limited L R (clipped e (Y x none)) e (fun k => Y x (some k)) a) ≤
      Fintype.card (Option I) * (v / e^2) := by
  let μ := fun i : Option I => i.elim b (fun k => matchProbability b (r * a k))
  refine (monotone_mass _ hp _ _ ?_).trans (simultaneous p Y μ e v hp he mom)
  intro x reject good
  have close := (clip_bound e (Y x none) b he hb (good none)).2.2
  rw [abs_sub_comm] at close
  exact reject (include_true _ _ r L R b _ e lo rate nn close (fun k => good (some k)))

end ClockRegions
