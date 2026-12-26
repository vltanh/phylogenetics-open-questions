module

public import ClusterCuts.ER

@[expose] public noncomputable section

namespace ClusterCuts

open Filter Finset
open scoped Classical Topology

private lemma cc_side {V : Type*} [DecidableEq V] [Fintype V]
    (G : Finset (V × V)) (A : Finset V) :
    0 < cutWeight (weightGraph G) univ A ↔
      ∃ u ∈ A, ∃ v ∉ A, (SimpleGraph.fromRel (fun x y => (x,y) ∈ G)).Adj u v := by
  have hnonneg (x y : V) : 0 ≤ weightGraph G x y := by unfold weightGraph; split <;> norm_num
  unfold cutWeight
  rw [sum_pos_iff_of_nonneg (fun u _ => sum_nonneg (fun v _ => hnonneg u v))]
  apply exists_congr
  intro u
  apply and_congr_right
  intro hu
  rw [sum_pos_iff_of_nonneg (fun v _ => hnonneg u v)]
  apply exists_congr
  intro v
  simp only [Finset.mem_sdiff, mem_univ, true_and]
  apply and_congr_right
  intro hv
  have ne : u ≠ v := fun e => hv (e ▸ hu)
  by_cases h : (u, v) ∈ G ∨ (v, u) ∈ G <;> simp [weightGraph, SimpleGraph.fromRel_adj, ne, h]

/-- Positive capacity across every proper cut is equivalent to reachability
between every pair of vertices. The edge set may use either orientation. -/
theorem robust_zero_iff_preconnected {V : Type*} [DecidableEq V] [Fintype V]
    (G : Finset (V × V)) :
    Robust (weightGraph G) 0 Finset.univ ↔
      (SimpleGraph.fromRel (fun x y => (x,y) ∈ G)).Preconnected := by
  let H := SimpleGraph.fromRel (fun x y => (x,y) ∈ G)
  constructor
  · intro h x y
    by_contra hn
    let A := univ.filter (H.Reachable x)
    have ha : x ∈ A := mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl _⟩
    have hb : y ∉ A := fun e => hn (mem_filter.mp e).2
    have side : ProperSide univ A := ⟨⟨x, ha⟩,
      (ssubset_iff_of_subset (subset_univ _)).mpr ⟨y, mem_univ _, hb⟩⟩
    obtain ⟨u, hu, v, hv, e⟩ := (cc_side G A).mp (h A side)
    exact hv (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.trans e.reachable⟩)
  · intro h A hA
    rw [cc_side]
    obtain ⟨x, hx⟩ := hA.1
    obtain ⟨y, _, hy⟩ := (ssubset_iff_of_subset hA.2.1).mp hA.2
    by_contra! hcut
    have reach : H.Reachable x y := h x y
    rw [SimpleGraph.reachable_iff_reflTransGen] at reach
    suffices Hclosed : ∀ z, Relation.ReflTransGen H.Adj x z → z ∈ A from hy (Hclosed y reach)
    intro z path
    induction path with
    | refl => exact hx
    | @tail u v h e ih =>
      by_contra hv
      exact hcut u ih v hv e

/-- For each supercritical connectivity coefficient, a positive logarithmic
cut threshold lies at the critical degree rate. -/
theorem cc_degree_choice (a : ℝ) (ha : 1 < a) :
    ∃ c : ℝ, 0 < c ∧ c < a ∧ degreeRate c a = 1 := by
  have ha' := zero_lt_one.trans ha
  let f (c : ℝ) := degreeRate c a
  have h0 : f 0 = a := by simp [f, degreeRate]
  have ha0 : f a = 0 := by simp [f, degreeRate, div_self ha'.ne']
  have hcont : Continuous f := by
    have eq : f = fun c : ℝ => a - c + a * ((c/a) * Real.log (c/a)) := by
      funext c
      dsimp [f, degreeRate]
      rw [← mul_assoc, mul_div_cancel₀ _ ha'.ne']
    rw [eq]
    exact (continuous_const.sub continuous_id).add
      (continuous_const.mul (Real.continuous_mul_log.comp (continuous_id.div_const a)))
  obtain ⟨c, hc, h⟩ := intermediate_value_Icc' ha'.le hcont.continuousOn
    (show 1 ∈ Set.Icc (f a) (f 0) from ⟨by rw [ha0]; norm_num, by rw [h0]; exact ha.le⟩)
  exact ⟨c, hc.1.lt_of_ne (by intro e; rw [← e, h0] at h; linarith),
    hc.2.lt_of_ne (by intro e; rw [e, ha0] at h; norm_num at h), h⟩

theorem er_threshold_mono (m : ℕ) (a k l : ℝ)
    (hp : a * Real.log (m:ℝ) / m ∈ Set.Icc 0 1) (hkl : k ≤ l) :
    erProbability m a l ≤ erProbability m a k := by
  let U := edgeUniverse (V := Fin m) (· < ·)
  let p := fun _ : Fin m × Fin m => a * Real.log (m:ℝ) / m
  exact chance_mono U p (fun _ _ => hp)
    (fun G => Robust (weightGraph G) l univ)
    (fun G => Robust (weightGraph G) k univ)
    (fun _ _ h A hA => hkl.trans_lt (h A hA))

theorem er_cc_threshold (a : ℝ) (ha : 1 < a) :
    Tendsto (fun m : ℕ => erProbability m a 0) atTop (nhds 1) := by
  have ha' := zero_lt_one.trans ha
  obtain ⟨c, hc, hca, root⟩ := cc_degree_choice a ha
  have h := er_cut_threshold a c a 0 (fun m => c * Real.log m) ha' hc hca root (by simp)
  rw [ite_eq_left (le_refl a)] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [within_valid _ ha'.le,
      logNatTop.eventually (eventually_gt_atTop 0)] with m hp hm
    exact er_threshold_mono m a _ _ hp (mul_pos hc hm).le
  · filter_upwards [within_valid _ ha'.le] with m hp
    exact chance_le_one (edgeUniverse (V := Fin m) (· < ·))
      (fun _ => a * Real.log (m:ℝ) / m) (fun _ _ => hp)
      (fun G => Robust (weightGraph G) 0 univ)

private lemma cc_isolate_expectation (a : ℝ) (ha : 0 < a) (h1 : a < 1) :
    Tendsto (fun m : ℕ => (m:ℝ) * binTail (m-1) (a * Real.log m / m) 0) atTop atTop := by
  let b := (1+a)/2
  have hab : a < b := by unfold b; linarith
  have hb : b < 1 := by unfold b; linarith
  let p (m : ℕ) : ℝ := a * Real.log m / m
  have hp : Tendsto p atTop (𝓝 0) := small_probability a
  have hp' : Tendsto (fun m => a / (1-p m)) atTop (𝓝 a) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := a)).div (tendsto_const_nhds.sub hp)
      (by norm_num : (1:ℝ)-0 ≠ 0)
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_rpow_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ)),
    hp.eventually (gt_mem_nhds zero_lt_one), hp'.eventually (gt_mem_nhds hab)]
    with m hm hu hr
  have hm' := zero_lt_one.trans hm
  have hL := Real.log_pos hm
  have hu' := sub_pos.mpr hu
  have hp0 : 0 < p m := div_pos (mul_pos ha hL) hm'
  have hcut : binTail (m-1) (p m) 0 = (1-p m)^(m-1) := by
    have hs : ((range (m-1+1)).filter fun i : ℕ => (i:ℝ) ≤ 0) = {0} := by
      ext i
      simp
    unfold binTail
    rw [hs]
    simp [binMass]
  change (m:ℝ) ^ (1-b) ≤ (m:ℝ) * binTail (m-1) (p m) 0
  rw [hcut, ← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_rpow hm', Real.log_mul hm'.ne' (by positivity), Real.log_pow]
  have lower : -(b * Real.log m) ≤ (m:ℝ) * Real.log (1 - p m) := by
    calc
      _ ≤ -(a / (1-p m) * Real.log m) :=
        neg_le_neg (mul_le_mul_of_nonneg_right hr.le hL.le)
      _ = (m:ℝ) * (1 - (1-p m)⁻¹) := by
        field_simp
        have e : p m * m = a * Real.log m := div_mul_cancel₀ _ hm'.ne'
        linarith only [e]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hu') hm'.le
  have hcast : ((m-1:ℕ):ℝ) ≤ m := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hlog := Real.log_nonpos hu'.le (sub_le_self _ hp0.le)
  linarith only [lower, mul_le_mul_of_nonpos_right hcast hlog]

theorem er_cc_subcritical (a : ℝ) (ha : 0 < a) (h1 : a < 1) :
    Tendsto (fun m : ℕ => erProbability m a 0) atTop (nhds 0) := by
  exact (single_region a ha).low ha (fun _ => 0) (cc_isolate_expectation a ha h1)

/-- Testing the zero cut threshold on the whole graph detects whether
the connected components procedure keeps it intact. -/
theorem er_cc_probability (m : ℕ) (a : ℝ) :
    independentEdgeProbability (edgeUniverse (V := Fin m) (· < ·))
      (fun _ _ => a * Real.log (m : ℝ) / m)
      (fun G => (SimpleGraph.fromRel (fun x y => (x,y) ∈ G)).Preconnected) =
        erProbability m a 0 := by
  have eq :
      (fun G : Finset (Fin m × Fin m) =>
        (SimpleGraph.fromRel (fun x y => (x,y) ∈ G)).Preconnected) =
        (fun G => Robust (weightGraph G) 0 Finset.univ) :=
    funext fun G => propext (robust_zero_iff_preconnected G).symm
  rw [eq]
  rfl

/-- The connected components procedure keeps one Erdős–Rényi block
precisely in the supercritical regime, away from the boundary. -/
theorem er_preconnected_limit (a : ℝ) (ha : 0 < a) (away : a ≠ 1) :
    Tendsto (fun m : ℕ =>
      independentEdgeProbability (edgeUniverse (V := Fin m) (· < ·))
        (fun _ _ => a * Real.log (m : ℝ) / m)
        (fun G => (SimpleGraph.fromRel (fun x y => (x,y) ∈ G)).Preconnected))
      atTop (nhds (if 1 < a then 1 else 0)) := by
  simp only [er_cc_probability]
  split
  · rename_i h
    exact er_cc_threshold a h
  · rename_i h
    exact er_cc_subcritical a ha (lt_of_le_of_ne (le_of_not_gt h) away)

end ClusterCuts
