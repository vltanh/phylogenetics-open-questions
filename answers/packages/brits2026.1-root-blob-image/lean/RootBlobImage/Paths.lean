module

public import RootBlobImage.Lift
public import RootBlobImage.PathDefs

@[expose] public section
noncomputable section

namespace RootBlobImage

open scoped BigOperators

/- Bernoulli's inequality, proved directly so the contraction estimate has no
external existence or image assumption. -/
theorem path_power_lower {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    1 - (n : ℝ) * (1 - t) ≤ t ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul := mul_le_mul_of_nonneg_right ih ht
    have hsq : 0 ≤ (n : ℝ) * (1 - t) ^ 2 := by positivity
    simp only [Nat.cast_succ, pow_succ]
    nlinarith

theorem path_power_lt_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (n : ℕ) (hn : 0 < n) : t ^ n < 1 := by
  have hle : ∀ k : ℕ, t ^ k ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      calc
        t ^ k * t ≤ 1 * t := mul_le_mul_of_nonneg_right ih ht0
        _ ≤ 1 := by simpa using ht1.le
  cases n with
  | zero => omega
  | succ n =>
    rw [pow_succ]
    calc
      t ^ n * t ≤ 1 * t := mul_le_mul_of_nonneg_right (hle n) ht0
      _ < 1 := by simpa using ht1

theorem path_coefficient_lower {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (length : ι → ℕ) (bound : ℕ)
    (hw : ∀ i, 0 ≤ weight i) (hs : Finset.univ.sum weight = 1)
    (hbound : ∀ i, length i ≤ bound) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - (bound : ℝ) * (1 - t) ≤ pathCoefficient weight length t := by
  have hterm : ∀ i, 1 - (bound : ℝ) * (1 - t) ≤ t ^ length i := by
    intro i
    have hcast : (length i : ℝ) ≤ (bound : ℝ) := by
      exact_mod_cast hbound i
    have hmul := mul_le_mul_of_nonneg_right hcast (sub_nonneg.mpr ht1)
    exact le_trans (by linarith) (path_power_lower ht0 (length i))
  have hsum :
      (∑ i, weight i * (1 - (bound : ℝ) * (1 - t))) ≤
      ∑ i, weight i * t ^ length i :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hterm i) (hw i))
  simpa only [← Finset.sum_mul, hs, one_mul, pathCoefficient] using hsum

theorem path_time_bounds {a : Channel} (ha : Strict a) (bound : ℕ) :
    0 < pathTime a bound ∧ pathTime a bound < 1 := by
  have hm := margin_pos ha
  have hm1 : margin a < 1 := by
    have h := (margin_bounds a).1
    have hx := ha.adm.x_pos
    linarith
  have hd : 0 < 2 * ((bound : ℝ) + 1) := by positivity
  have hd1 : 1 ≤ 2 * ((bound : ℝ) + 1) := by
    have hb : 0 ≤ (bound : ℝ) := by positivity
    linarith
  have hq0 := div_pos hm hd
  have hq1 : margin a / (2 * ((bound : ℝ) + 1)) < 1 := by
    apply (div_lt_iff₀ hd).2
    simpa only [one_mul] using lt_of_lt_of_le hm1 hd1
  dsimp [pathTime]
  constructor <;> linarith

theorem path_coefficient_gap {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (length : ι → ℕ) (bound : ℕ)
    (hw : ∀ i, 0 ≤ weight i) (hs : Finset.univ.sum weight = 1)
    (hbound : ∀ i, length i ≤ bound) {a : Channel} (ha : Strict a) :
    0 < pathCoefficient weight length (pathTime a bound) ∧
    1 - margin a < pathCoefficient weight length (pathTime a bound) := by
  have ht := path_time_bounds ha bound
  have hl := path_coefficient_lower weight length bound hw hs hbound ht.1.le ht.2.le
  have hm := margin_pos ha
  have hd : 0 < 2 * ((bound : ℝ) + 1) := by positivity
  have hsmall : (bound : ℝ) * (1 - pathTime a bound) < margin a := by
    calc
      (bound : ℝ) * (1 - pathTime a bound) =
          ((bound : ℝ) * margin a) / (2 * ((bound : ℝ) + 1)) := by
        dsimp [pathTime]
        ring
      _ < margin a := by
        apply (div_lt_iff₀ hd).2
        have hp : 0 < margin a * ((bound : ℝ) + 2) := by positivity
        nlinarith
  have hg : 1 - margin a < pathCoefficient weight length (pathTime a bound) := by
    linarith
  have hbase : 0 < 1 - margin a := by
    have hb := (margin_bounds a).1
    have hx := ha.adm.x_pos
    linarith
  exact ⟨lt_trans hbase hg, hg⟩

theorem path_mixture_factor {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (length : ι → ℕ) (t : ℝ) (b : Channel) :
    pathMixture weight length t b = mul b (jc (pathCoefficient weight length t)) := by
  apply Channel.ext <;>
    dsimp [pathMixture, mul, jc, pathCoefficient] <;>
    rw [Finset.mul_sum] <;>
    apply Finset.sum_congr rfl <;>
    intro i hi <;> ring

theorem path_mixture_inverse {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (length : ι → ℕ) (t : ℝ) (a : Channel)
    (hc : pathCoefficient weight length t ≠ 0) :
    pathMixture weight length t (amplify a (pathCoefficient weight length t)) = a := by
  rw [path_mixture_factor]
  apply Channel.ext <;> dsimp [mul, jc, amplify] <;> field_simp [hc]

/- The construction is rational in the target coordinates and the finite
switching weights. All ordinary edges are `jc (pathTime a bound)`, and the
common amplifier is the displayed `pathAmplifier`. -/
theorem path_lift {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (length : ι → ℕ) (bound : ℕ)
    (hw : ∀ i, 0 < weight i) (hs : Finset.univ.sum weight = 1)
    (hlen : ∀ i, 1 ≤ length i) (hbound : ∀ i, length i ≤ bound)
    {a : Channel} (ha : Strict a) (f : Family) (hf : InFamily f a) :
    0 < pathTime a bound ∧ pathTime a bound < 1 ∧
    Strict (pathAmplifier a weight length bound) ∧
    InFamily f (pathAmplifier a weight length bound) ∧
    (∀ i, Strict (jc (pathTime a bound ^ length i))) ∧
    pathMixture weight length (pathTime a bound)
      (pathAmplifier a weight length bound) = a := by
  have ht := path_time_bounds ha bound
  have hc := path_coefficient_gap weight length bound (fun i => (hw i).le) hs hbound ha
  refine ⟨ht.1, ht.2, ?_, ?_, ?_, ?_⟩
  · exact amplified_strict_of_gap ha hc.1 hc.2
  · exact amplify_in_family hf _
  · intro i
    exact jc_strict (pow_pos ht.1 _) (path_power_lt_one ht.1.le ht.2 _ (hlen i))
  · exact path_mixture_inverse weight length (pathTime a bound) a (ne_of_gt hc.1)

/- Every stochastic interior JC target is strict, so this gives a universal
JC lift for every finite positive two-terminal path mixture in the interface. -/
theorem jc_path_lift {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (length : ι → ℕ) (bound : ℕ)
    (hw : ∀ i, 0 < weight i) (hs : Finset.univ.sum weight = 1)
    (hlen : ∀ i, 1 ≤ length i) (hbound : ∀ i, length i ≤ bound)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < pathTime (jc q) bound ∧ pathTime (jc q) bound < 1 ∧
    Strict (pathAmplifier (jc q) weight length bound) ∧
    InFamily .JC (pathAmplifier (jc q) weight length bound) ∧
    (∀ i, Strict (jc (pathTime (jc q) bound ^ length i))) ∧
    pathMixture weight length (pathTime (jc q) bound)
      (pathAmplifier (jc q) weight length bound) = jc q := by
  exact path_lift weight length bound hw hs hlen hbound (jc_strict hq0 hq1)
    .JC (jc_in_family .JC q)

theorem jc_marginal {ι : Type*} [Fintype ι] (weight q : ι → ℝ)
    (hs : Finset.univ.sum weight = 1) (g : Fin 4 → Fin 4 → ℝ) :
    ∑ i, weight i * jcResponse (q i) g = jcResponse (∑ i, weight i * q i) g := by
  unfold jcResponse
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  let k : ℝ := if x = y then 3 else -1
  have hf (i : ι) : weight i * ((1 + k * q i) / 16 * g x y) =
      weight i * (g x y / 16) + (weight i * q i) * (k * g x y / 16) := by ring
  simp only [← show k = (if x = y then 3 else -1 : ℝ) from rfl, hf,
    Finset.sum_add_distrib, ← Finset.sum_mul, hs]
  ring

theorem jc_glue {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (length : ι → ℕ) (bound : ℕ)
    (hw : ∀ i, 0 < weight i) (hs : Finset.univ.sum weight = 1)
    (hlen : ∀ i, 1 ≤ length i) (hbound : ∀ i, length i ≤ bound)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (g : Fin 4 → Fin 4 → ℝ) :
    ∑ i, weight i * jcResponse ((pathAmplifier (jc q) weight length bound).x *
      pathTime (jc q) bound ^ length i) g = jcResponse q g := by
  rw [jc_marginal weight _ hs]
  have h := (jc_path_lift weight length bound hw hs hlen hbound hq0 hq1).2.2.2.2.2
  exact congrArg (fun r => jcResponse r g) (congrArg Channel.x h)

end RootBlobImage
