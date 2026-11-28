import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Analytic rigidity lemmas for identification of a finite site-rate law.
The statistical and generic-incidence arguments are in the accompanying paper. -/
open Filter Topology
open scoped BigOperators

namespace PairwiseRates

noncomputable def laplace {ι : Type*} [Fintype ι] (w r : ι → ℝ) (t : ℝ) :=
  ∑ i, w i * Real.exp (-(r i) * t)

/-- Strip off the largest exponential. Its coefficient survives at negative infinity. -/
theorem laplace_tail {ι : Type*} [Fintype ι] (w r : ι → ℝ) (j : ι)
    (hmax : ∀ i, i ≠ j → w i ≠ 0 → r i < r j) :
    Tendsto (fun t => laplace w r t * Real.exp (r j * t)) atBot (𝓝 (w j)) := by
  classical
  have hterm : ∀ i, Tendsto (fun t : ℝ => w i * Real.exp ((r j - r i) * t))
      atBot (𝓝 (if i = j then w j else 0)) := by
    intro i
    by_cases hij : i = j
    · subst i
      simp
    · by_cases hz : w i = 0
      · simp [hz, hij]
      have ht := Tendsto.const_mul_atBot (sub_pos.mpr (hmax i hij hz))
            (tendsto_id : Tendsto (id : ℝ → ℝ) atBot atBot)
      simpa [hij, Function.comp_def] using
        ((Real.tendsto_exp_atBot.comp ht).const_mul (w i))
  have hs := tendsto_finset_sum Finset.univ (fun i _ => hterm i)
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
  apply hs.congr
  intro t
  unfold laplace
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The log transform of a positive law has a linear asymptote. -/
theorem log_laplace_tail {ι : Type*} [Fintype ι] (w r : ι → ℝ) (j : ι)
    (hw : ∀ i, 0 ≤ w i) (hwj : 0 < w j) (hmax : ∀ i, i ≠ j → w i ≠ 0 → r i < r j) :
    Tendsto (fun t => Real.log (laplace w r t) + r j * t) atBot (𝓝 (Real.log (w j))) := by
  classical
  have h := (Real.continuousAt_log hwj.ne').tendsto.comp (laplace_tail w r j hmax)
  apply h.congr
  intro t
  have hp : 0 < laplace w r t := Finset.sum_pos'
    (fun i _ => mul_nonneg (hw i) (Real.exp_pos _).le)
    ⟨j, Finset.mem_univ _, mul_pos hwj (Real.exp_pos _)⟩
  simp [Function.comp_def, Real.log_mul hp.ne' (Real.exp_pos _).ne']

/-- The mean-one convention fixes the derivative at the origin. -/
theorem laplace_deriv_zero {ι : Type*} [Fintype ι] (w r : ι → ℝ)
    (hm : ∑ i, w i * r i = 1) : HasDerivAt (laplace w r) (-1) 0 := by
  have ht (i : ι) : HasDerivAt (fun t : ℝ => w i * Real.exp (-(r i)*t)) (-(w i*r i)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-(r i))).exp.const_mul (w i))
  change HasDerivAt (fun t => ∑ i, w i * Real.exp (-(r i)*t)) (-1) 0
  simpa [Finset.sum_neg_distrib, hm] using
    (HasDerivAt.sum (u := Finset.univ) (fun i _ => ht i))

/-- Uniqueness of a finite signed law on the union of the two supports.
Absent atoms are represented by zero weights. Equality on a left tail suffices. -/
theorem law_of_laplace_eq {ι : Type*} [Fintype ι] (r w v : ι → ℝ)
    (hr : Function.Injective r) (heq : ∀ᶠ t in atBot, laplace w r t = laplace v r t) :
    w = v := by
  classical
  by_contra h
  let d := fun i => w i - v i
  let S := Finset.univ.filter (fun i => d i ≠ 0)
  have hs : S.Nonempty := by
    by_contra hempty
    apply h
    funext i
    by_contra hne
    exact hempty ⟨i, by simp [S, d, sub_ne_zero.mpr hne]⟩
  obtain ⟨j, hj, hmax⟩ := S.exists_max_image r hs
  have ht := laplace_tail d r j (fun i hij hn =>
    lt_of_le_of_ne (hmax i (by simpa [S] using hn)) (fun he => hij (hr he)))
  have hz : Tendsto (fun _ : ℝ => (0 : ℝ)) atBot (𝓝 (d j)) := by
    apply ht.congr'
    filter_upwards [heq] with t htv
    have : laplace d r t = laplace w r t - laplace v r t := by
      simp only [laplace, d, sub_mul, Finset.sum_sub_distrib]
    simp [this, htv]
  exact (Finset.mem_filter.mp hj).2 (tendsto_const_nhds_iff.mp hz).symm

/-- Two log tails and an inverse relation determine the asymptote of the change of scale. -/
theorem inverse_asymptote {f g h : ℝ → ℝ} {u v a b : ℝ}
    (hv : v ≠ 0) (hf : Tendsto (fun x => f x + u * x) atBot (𝓝 a))
    (hg : Tendsto (fun y => g y + v * y) atBot (𝓝 b))
    (hh : Tendsto h atBot atBot) (heq : ∀ᶠ x in atBot, g (h x) = f x) :
    Tendsto (fun x => h x - (u / v) * x) atBot (𝓝 ((b-a)/v)) := by
  have hlim := ((hg.comp hh).sub hf).div_const v
  apply hlim.congr'
  filter_upwards [heq] with x hx
  dsimp [Function.comp_def]
  rw [hx]
  field_simp
  ring

/-- A function with an affine left asymptote and one exact translation increment is
affine on the entire left interval. B is an arbitrary upper endpoint. -/
theorem translation_rigidity {h : ℝ → ℝ} {a b s k B : ℝ} (hs : 0 < s)
    (htail : Tendsto (fun x => h x - a*x) atBot (𝓝 b))
    (hshift : ∀ x ≤ B, h x - h (x-s) = k) :
    ∀ x ≤ B, h x = a*x+b := by
  have hleft : Tendsto (fun x : ℝ => x-s) atBot atBot := by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right atBot (-s)
      (tendsto_id : Tendsto (id : ℝ → ℝ) atBot atBot)
  have hdiff := htail.sub (htail.comp hleft)
  have hconst : Tendsto (fun _ : ℝ => k-a*s) atBot (𝓝 (b-b)) := by
    apply hdiff.congr'
    filter_upwards [eventually_le_atBot B] with x hx
    simp only [Function.comp_apply]
    linarith [hshift x hx]
  have hk := tendsto_nhds_unique hconst tendsto_const_nhds
  intro x hx
  have hit (n : ℕ) : h (x - (n : ℝ)*s) - a*(x-(n : ℝ)*s) = h x - a*x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hns : 0 ≤ (n : ℝ)*s := mul_nonneg (Nat.cast_nonneg _) hs.le
      have hz := hshift (x-(n : ℝ)*s) (by linarith)
      rw [Nat.cast_succ, add_mul, one_mul]
      have he : x - ((n : ℝ)*s+s) = x - (n : ℝ)*s-s := by ring
      rw [he]
      linarith
  have hseq : Tendsto (fun n : ℕ => x - (n : ℝ)*s) atTop atBot := by
    have ht := Tendsto.atTop_mul_const hs (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [sub_eq_add_neg, Function.comp_def] using tendsto_atBot_add_const_left atTop x (tendsto_neg_atTop_atBot.comp ht)
  have hlim : Tendsto (fun _ : ℕ => h x - a*x) atTop (𝓝 b) :=
    (htail.comp hseq).congr hit
  linarith [tendsto_nhds_unique hlim tendsto_const_nhds]

/-- On each left interval, an analytic non-affine inverse distortion gives a discrete
set of solutions to any anchor translation equation. -/
theorem isolated_translation {h : ℝ → ℝ} {a b s k B : ℝ} (hs : 0 < s)
    (ha : AnalyticOnNhd ℝ h (Set.Iic B))
    (ht : Tendsto (fun x => h x - a*x) atBot (𝓝 b))
    (hne : ∃ x ≤ B, h x ≠ a*x+b) :
    ∀ᶠ x in codiscreteWithin (Set.Iic B), h x - h (x-s) ≠ k := by
  have hdiff : AnalyticOnNhd ℝ (fun x => h x - h (x-s)) (Set.Iic B) := by
    intro x hx
    have hxs : x-s ∈ Set.Iic B := (sub_le_self x hs.le).trans hx
    have hg : AnalyticAt ℝ (fun z : ℝ => z - s) x :=
      (analyticAt_id (𝕜 := ℝ) (z := x)).sub (analyticAt_const (v := s))
    exact (ha x hx).sub ((ha _ hxs).comp (f := fun z : ℝ => z-s) hg)
  have hconst : AnalyticOnNhd ℝ (fun _ : ℝ => k) (Set.Iic B) := fun _ _ => analyticAt_const
  rcases hdiff.eqOn_or_eventually_ne_of_preconnected hconst isPreconnected_Iic with hall | hd
  · obtain ⟨x, hx, hn⟩ := hne
    exact (hn (translation_rigidity hs ht (fun z hz => hall hz) x hx)).elim
  · exact hd

/-- Distinct normalized finite laws have isolated anchor collisions. The input h
is their analytic inverse change of scale on a left interval. Both laws are indexed
on the union of their support and j,k are their respective largest occupied atoms. -/
theorem finite_law_anchor_isolation {ι : Type*} [Fintype ι] (r w v : ι → ℝ)
    (hr : Function.Injective r) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (mw : ∑ i, w i * r i = 1) (mv : ∑ i, v i * r i = 1) (different : w ≠ v)
    (j k : ι) (wj : 0 < w j) (vk : 0 < v k) (rk : r k ≠ 0)
    (maxw : ∀ i, i ≠ j → w i ≠ 0 → r i < r j)
    (maxv : ∀ i, i ≠ k → v i ≠ 0 → r i < r k)
    (h : ℝ → ℝ) {B s b : ℝ} (hB : 0 < B) (hs : 0 < s)
    (ha : AnalyticOnNhd ℝ h (Set.Iic B)) (hbot : Tendsto h atBot atBot) (hzero : h 0 = 0)
    (inverse : ∀ x ≤ B, laplace v r (h x) = laplace w r x) :
    ∀ᶠ x in codiscreteWithin (Set.Iic B), h x - h (x-s) ≠ b := by
  have hi : ∀ᶠ x in atBot, Real.log (laplace v r (h x)) = Real.log (laplace w r x) :=
    (eventually_le_atBot B).mono fun x hx => congrArg Real.log (inverse x hx)
  have tail := inverse_asymptote rk (log_laplace_tail w r j hw wj maxw)
    (log_laplace_tail v r k hv vk maxv) hbot hi
  apply isolated_translation hs ha tail
  by_contra! aff
  let a := r j / r k
  let b₀ := (Real.log (v k)-Real.log (w j))/r k
  have hz : b₀ = 0 := by simpa [hzero, b₀] using (aff 0 hB.le).symm
  have lin (x : ℝ) (hx : x ≤ B) : h x = a*x := by
    have haff : h x = a*x+b₀ := aff x hx
    simpa [hz] using haff
  have eqn : (fun x => laplace v r (a*x)) =ᶠ[𝓝 0] laplace w r :=
    (eventually_lt_nhds hB).mono fun x hx => by simpa [lin x hx.le] using inverse x hx.le
  have dv₀ : HasDerivAt (laplace v r) (-1) (a * id 0) := by simpa using laplace_deriv_zero v r mv
  have dv := dv₀.comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul a)
  have da : HasDerivAt (fun x => laplace v r (a*x)) (-a) 0 := by
    simpa [Function.comp_def] using dv
  have single : a = 1 := by
    have he := (da.congr_of_eventuallyEq eqn.symm).unique (laplace_deriv_zero w r mw)
    linarith
  apply different (law_of_laplace_eq r w v hr _)
  filter_upwards [eventually_le_atBot B] with x hx
  simpa [lin x hx, single] using (inverse x hx).symm

/-- If h(u*x) scales h(x) with the same ratio, its normalized derivative at the origin
fixes h on the entire ray segment. The statement only uses sequential limits. -/
theorem dilation_rigidity {h : ℝ → ℝ} {u x m : ℝ} (hu : 0 < u) (hu1 : u < 1) (hx : 0 < x)
    (hscale : ∀ y, 0 < y → y ≤ x → h (u*y) = u*h y)
    (hslope : Tendsto (fun n : ℕ => h (u^n*x)/(u^n*x)) atTop (𝓝 m)) :
    h x = m*x := by
  have hi (n : ℕ) : h (u^n*x) = u^n*h x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, hscale _ (mul_pos (pow_pos hu _) hx)
        (by simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hu.le hu1.le) hx.le), ih]
      ring
  have he (n : ℕ) : h (u^n*x)/(u^n*x) = h x / x := by
    rw [hi]
    field_simp
    ring
  have hl := tendsto_nhds_unique (hslope.congr he) tendsto_const_nhds
  exact (div_eq_iff hx.ne').mp hl.symm

/-- Competing dilation factors are equal, and a mean-one distortion satisfying a
dilation identity must fix every point on the segment. -/
theorem normalized_dilation {h : ℝ → ℝ} {u v x : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hx : 0 < x)
    (slope : Tendsto (fun y => h y / y) (𝓝[>] (0 : ℝ)) (𝓝 1))
    (scale : ∀ y, 0 < y → y ≤ x → h (u*y) = v*h y) :
    v = u ∧ h x = x := by
  have seq (z : ℝ) (hz : 0 < z) :
      Tendsto (fun n : ℕ => u^n*z) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hu.le hu1).mul_const z
    · exact Filter.Eventually.of_forall fun n => mul_pos (pow_pos hu n) hz
  have hlim := slope.comp (seq x hx)
  have hlim' := slope.comp (seq (u*x) (mul_pos hu hx))
  have he (n : ℕ) : h (u^n*(u*x))/(u^n*(u*x)) = (v/u)*(h (u^n*x)/(u^n*x)) := by
    have hle : u^n*x ≤ x := by
      simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hu.le hu1.le) hx.le
    rw [show u^n*(u*x) = u*(u^n*x) by ring, scale _ (mul_pos (pow_pos hu _) hx) hle]
    field_simp
  have hratio := tendsto_nhds_unique (hlim'.congr he) (hlim.const_mul (v/u))
  have hv : v = u := by
    have hdiv : v / u = 1 := by simpa using hratio.symm
    exact (div_eq_one_iff_eq hu.ne').mp hdiv
  refine ⟨hv, ?_⟩
  subst v
  simpa using dilation_rigidity hu hu1 hx scale hlim

/-- Every quartet equality gives one shifted-difference equation for the mobile leaf. -/
theorem anchor_equation {h : ℝ → ℝ} {t A B C D : ℝ}
    (eqSums : h (t+A) + h C = h (t+B) + h D) :
    h (t+A) - h (t+B) = h D - h C := by linarith

end PairwiseRates
