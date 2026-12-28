module

public import ConfidenceNetworks.Scores
public import ConfidenceNetworks.Student

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

variable {m r : ℕ}

theorem studentScores_measurable : Measurable (studentScores (p := p) (r := r)) := by
  refine measurable_pi_iff.mpr fun j => ?_
  have he : Measurable (fun (Z : Readings (r+1) p) d => Z d j) := by fun_prop
  exact pivot_measurable.comp he

theorem grouped_sample {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → Readings n p}
    {θ : Fin p → ℝ} {s : Covariance p} {w : Fin n → ℝ}
    (e : Fin m × Fin (r+1) ↪ Fin n) (size : 2 ≤ n) (h : PrecisionGaussian μ W θ s w) :
    Sample μ (fun ω => grouped e (gaussianRows (W ω) θ w)) :=
  ((contrast_sample size h).blocks_sample e).apply studentScores_measurable

theorem grouped_coordinate {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → Readings n p}
    {θ : Fin p → ℝ} {s : Covariance p} {w : Fin n → ℝ}
    (e : Fin m × Fin (r+1) ↪ Fin n) (size : 2 ≤ n) (h : PrecisionGaussian μ W θ s w)
    (b : Fin m) (j : Fin p) :
    μ.map (fun ω => grouped e (gaussianRows (W ω) θ w) b j) = student r := by
  let Z := fun ω => gaussianRows (W ω) θ w
  let x := fun ω d => Z ω (e (b,d)) j
  have hi : Function.Injective (fun d => e (b,d)) := fun _ _ he => (Prod.mk.inj (e.injective he)).2
  have hZ := weighted_gaussian_contrasts μ W θ s w size h
  have mx : Measurable x := measurable_pi_iff.mpr fun d =>
    measurable_pi_iff.mp (measurable_pi_iff.mp hZ.1 (e (b,d))) j
  have hx : iIndepFun (fun d ω => x ω d) μ :=
    ((rows_independent hZ).precomp hi).comp (fun _ y => y j) fun _ => measurable_pi_apply j
  exact pivot_reference mx hx (Real.sqrt_pos.mpr (h.2.2.2.2.1 j))
    fun d => scalar_normal hZ (e (b,d)) j

theorem grouped_coordinate_atomless {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → Readings n p} {θ : Fin p → ℝ} {s : Covariance p} {w : Fin n → ℝ}
    (e : Fin m × Fin (r+1) ↪ Fin n) (hr : 0 < r) (size : 2 ≤ n)
    (h : PrecisionGaussian μ W θ s w) (b : Fin m) (j : Fin p) (t : ℝ) :
    μ {ω | grouped e (gaussianRows (W ω) θ w) b j = t} = 0 := by
  have hm := measurable_pi_iff.mp ((grouped_sample e size h).row b) j
  change μ ((fun ω => grouped e (gaussianRows (W ω) θ w) b j) ⁻¹' {t}) = 0
  rw [← Measure.map_apply hm (measurableSet_singleton _), grouped_coordinate e size h,
    student_atomless hr]

theorem groupedCovers_iff (hm : 0 < m) (hn : 0 < n)
    (e : Fin m × Fin (r+1) ↪ Fin n) (he : e (base hm, 0) = base hn)
    (W : Readings n p) {θ : Fin p → ℝ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {S : Finset (Fin p)} (hs : S.Nonempty) (k : Fin (m+1)) {j : Fin p} (hj : 0 ≤ θ j) :
    groupedCovers hm e W θ w S k j ↔
      accepts (fun i => peak S (grouped e (gaussianRows W θ w) i))
        (grouped e (gaussianRows W θ w) (base hm) j) k := by
  let Z := gaussianRows W θ w
  let U := gaussianRows W (fun _ => 0) w
  let d := lengthScale (fun t => blocks e Z (base hm) t j)
  let x := fun i => peak S (grouped e Z i)
  have heq (i t) (ht : (i,t) ≠ (base hm, (0 : Fin (r+1)))) : U (e (i,t)) = Z (e (i,t)) := by
    have hne : (e (i,t)).val ≠ 0 := fun h => ht (e.injective
      ((show e (i,t) = base hn from Fin.ext h).trans he.symm))
    funext u
    simp only [U, Z, gaussianRows, hne, ↓reduceIte]
  have hd : lengthScale (fun t => blocks e U (base hm) t j) = d := by
    unfold d lengthScale
    congr 1
    refine sum_congr rfl fun t ht => ?_
    have hne : t ≠ 0 := fun h => (mem_filter.mp ht).2 (congrArg Fin.val h)
    simp only [blocks, heq _ _ (show (base hm, t) ≠ (base hm, (0 : Fin (r+1))) from
      fun h => hne (Prod.mk.inj h).2)]
  have hc : cut (fun b => peak S (grouped e U b)) k.val = cut x k.val := by
    refine cut_peers _ _ (fun b hb => ?_) _
    have hn' : b ≠ base hm := fun h => (mem_filter.mp hb).2 (congrArg Fin.val h)
    have hg : blocks e U b = blocks e Z b := funext fun t =>
      heq b t (fun h => hn' (Prod.mk.inj h).1)
    change peak S (studentScores (blocks e U b)) = peak S (studentScores (blocks e Z b))
    rw [hg]
  have hg : grouped e Z (base hm) j = |Real.sqrt (precision w n) *
      (weightedMean W w n j - θ j)| / d := by
    change |Z (e (base hm, 0)) j| / d = _
    rw [he]
    simp [Z, gaussianRows, base]
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  change (0 ≤ θ j ∧ (m ≤ k.val ∨ lengthScale (fun t => blocks e U (base hm) t j) = 0 ∨ _)) ↔
    m ≤ k.val ∨ grouped e Z (base hm) j ≤ cut x k.val
  rw [and_iff_right hj, hg, hd]
  by_cases hk : m ≤ k.val
  · exact iff_of_true (Or.inl hk) (Or.inl hk)
  rw [or_iff_right hk, or_iff_right hk]
  rcases eq_or_lt_of_le hd0 with h | h
  · have hx : 0 ≤ cut x k.val := cut_nonneg x (fun i => peak_nonneg hs
      (fun v _ => pivot_nonneg (fun t => blocks e Z i t v))) (not_le.mp hk)
    exact iff_of_true (Or.inl h.symm) (by rw [← h, div_zero]; exact hx)
  · rw [or_iff_right h.ne', endpoints (Real.sqrt_pos.mpr (precision_pos hw hn le_rfl)) h]
    rw [hc]

theorem grouped_rectangle (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (S : Finset (Fin p)) (α : ℝ) (size : 2 ≤ n) (nonempty : S.Nonempty)
    (level : 0 < α ∧ α < 1) (law : PrecisionGaussian μ W θ «Σ» w)
    (nonnegative : ∀ j ∈ S, 0 ≤ θ j) (hm : 0 < m) (hr : 0 < r)
    (e : Fin m × Fin (r+1) ↪ Fin n) (anchor : (e (base hm, 0)).val = 0) :
    probability μ α m (fun ω k => ∀ j ∈ S, groupedCovers hm e (W ω) θ w S k j) = 1 - α := by
  let U := fun ω => grouped e (gaussianRows (W ω) θ w)
  have h0 (ω b j) : 0 ≤ U ω b j :=
    pivot_nonneg (fun t => blocks e (gaussianRows (W ω) θ w) b t j)
  have he (ω k) : (∀ j ∈ S, groupedCovers hm e (W ω) θ w S k j) ↔
      ∀ j ∈ S, accepts (fun b => peak S (U ω b)) (U ω (base hm) j) k :=
    forall_congr' fun j => forall_congr' fun hj =>
      groupedCovers_iff hm (by omega) e (Fin.ext anchor) (W ω) law.2.1 nonempty k (nonnegative j hj)
  simp only [he]
  exact peak_coverage (grouped_sample e size law) nonempty hm
    (fun b j _ => grouped_coordinate_atomless e hr size law b j) (fun ω b j _ => h0 ω b j) level

theorem grouped_balance (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (S : Finset (Fin p)) (α : ℝ) (i j : Fin p) (size : 2 ≤ n) (hi : i ∈ S) (hj : j ∈ S)
    (law : PrecisionGaussian μ W θ «Σ» w) (nonnegative : ∀ b ∈ S, 0 ≤ θ b) (hm : 0 < m)
    (e : Fin m × Fin (r+1) ↪ Fin n) (anchor : (e (base hm, 0)).val = 0) :
    probability μ α m (fun ω k => groupedCovers hm e (W ω) θ w S k i) =
      probability μ α m (fun ω k => groupedCovers hm e (W ω) θ w S k j) := by
  have hs : S.Nonempty := ⟨i, hi⟩
  simp only [groupedCovers_iff hm (by omega) e (Fin.ext anchor) _ law.2.1 hs _ (nonnegative i hi),
    groupedCovers_iff hm (by omega) e (Fin.ext anchor) _ law.2.1 hs _ (nonnegative j hj)]
  exact (grouped_sample e size law).balance hm hs i j α
    ((grouped_coordinate e size law (base hm) i).trans
      (grouped_coordinate e size law (base hm) j).symm)

end ConfidenceNetworks
