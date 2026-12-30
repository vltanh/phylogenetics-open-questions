module

public import ClusterCuts.ER
public import ClusterCuts.Decouple

@[expose] public noncomputable section

namespace ClusterCuts

open Finset Filter Real
open scoped Classical Topology

private def positiveDegrees (m : ℕ) (p t : ℝ) :=
  chance (edgeUniverse (V := Fin m) (· < ·)) (fun _ => p)
    (fun G => ∀ x, t < cutWeight (weightGraph G) univ {x})

private lemma larger_cuts_error (m : ℕ) (a t : ℝ) (hm : 2 ≤ m)
    (hp : a * log m / m ∈ Set.Icc 0 1) :
    positiveDegrees m (a * log m / m) t - erProbability m a t ∈
      Set.Icc 0 (∑ A ∈ (univ : Finset (Fin m)).powerset.filter
        (fun A => 2 ≤ A.card ∧ A.card ≤ m/2),
          binTail (A.card * (m - A.card)) (a * log m / m) t) := by
  let U := edgeUniverse (V := Fin m) (· < ·)
  let S := (univ : Finset (Fin m))
  let p := fun _ : Fin m × Fin m => a * log m / m
  let low := fun A (G : Finset (Fin m × Fin m)) => cutWeight (weightGraph G) S A ≤ t
  let sides := S.powerset.filter (fun A => 2 ≤ A.card ∧ A.card ≤ m/2)
  let many := fun G => ∃ A ∈ sides, low A G
  let pass := fun G => Robust (weightGraph G) t S
  let high := fun G => ∀ x, t < cutWeight (weightGraph G) S {x}
  have hv : ∀ e ∈ U, p e ∈ Set.Icc 0 1 := fun _ _ => hp
  have size : S.card = m := by simp [S]
  have orient : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ((x,y) ∈ U ↔ (y,x) ∉ U) := by
    intro x _ y _ ne
    simp only [U,edge_mem]
    omega
  change chance U p high - chance U p pass ∈ Set.Icc 0 _
  constructor
  · apply sub_nonneg.mpr
    apply chance_mono U p hv
    intro G _ h x
    have proper : {x} ⊂ S := by
      refine ⟨subset_univ _, ?_⟩
      intro sub
      have := card_le_card sub
      rw [size, card_singleton] at this
      omega
    exact h {x} ⟨singleton_nonempty _, proper⟩
  · have cover : chance U p high ≤ chance U p (fun G => pass G ∨ many G) := by
      apply chance_mono U p hv
      intro G _ h
      apply or_iff_not_imp_left.mpr
      intro bad
      obtain ⟨A,sub,ne,small,cheap⟩ := small_witness bad
      have ne1 : A.card ≠ 1 := by
        intro eq
        obtain ⟨x,rfl⟩ := card_eq_one.mp eq
        exact (h x).not_ge cheap
      rw [size] at small
      have pos := card_pos.mpr ne
      exact ⟨A,mem_filter.mpr ⟨mem_powerset.mpr sub, by omega, small⟩,cheap⟩
    have h := cover.trans (chance_or_le U p hv pass many)
    apply sub_le_iff_le_add'.mpr
    apply le_trans h
    apply add_le_add le_rfl
    apply le_trans (chance_union_le U p hv sides low)
    apply sum_le_sum
    intro A ha
    have eq := internal_cut_binTail S A U p (a * log m / m) t
      (mem_powerset.mp (mem_filter.mp ha).1) orient (fun _ _ _ _ => rfl)
    rw [size] at eq
    exact eq.le

private lemma poisson_error (m : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) :
    exp (-((m:ℝ)*q)) - (1-q)^m ∈ Set.Icc 0 ((m:ℝ)*q * q/(1-q)) := by
  have pos := sub_pos.mpr hq1
  have h := Real.log_le_sub_one_of_pos pos
  have h' := Real.one_sub_inv_le_log_of_pos pos
  have le : m * log (1-q) ≤ -((m:ℝ)*q) := by
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m)]
  have ge : -((m:ℝ)*q) - ((m:ℝ)*q * q/(1-q)) ≤ m * log (1-q) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) m))
    exact le_of_eq (by field_simp; ring)
  rw [← Real.exp_log (pow_pos pos m), Real.log_pow]
  constructor
  · exact sub_nonneg.mpr (exp_le_exp.mpr le)
  · have lo := exp_le_exp.mpr ge
    rw [sub_eq_add_neg, exp_add] at lo
    have h1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg m) hq))
    have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (-((m:ℝ)*q*q/(1-q))))
      (exp_pos (-((m:ℝ)*q))).le
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (m:ℝ)*q*q/(1-q))
    linarith only [lo, h2, h3]

private lemma dependence_error (m : ℕ) (p t B : ℝ) (hp : 0 ≤ p) (hp1 : p < 1)
    (bound : (m:ℝ) * binTail (m-1) p t ≤ B) :
    positiveDegrees m p t - (1-binTail (m-1) p t)^m ∈ Set.Icc 0 (B^2*p/(1-p)) := by
  let U := edgeUniverse (V := Fin m) (· < ·)
  have orient (x y : Fin m) (hne : x ≠ y) : (x,y) ∈ U ↔ (y,x) ∉ U := by
    simp only [U,edge_mem]
    omega
  have loopless (x : Fin m) : (x,x) ∉ U := by simp [U,edge_mem]
  have h := degree_decoupling U p t hp hp1 orient loopless
  rw [Fintype.card_fin] at h
  refine ⟨h.1,h.2.trans ?_⟩
  have hcard : (U.card : ℝ) ≤ (m : ℝ)^2 := by
    have h := card_le_univ U
    simp only [Fintype.card_prod,Fintype.card_fin] at h
    rw [sq]
    exact_mod_cast h
  have hq := binTail_nonneg (m-1) p t ⟨hp,hp1.le⟩
  have hpos := sub_pos.mpr hp1
  calc
    _ ≤ (m:ℝ)^2 * (p * binTail (m-1) p t * binTail (m-1) p t / (1-p)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ((m:ℝ)*binTail (m-1) p t)^2*p/(1-p) := by ring
    _ ≤ _ := by gcongr

/-- The zero-count approximation uses the exact binomial tail, so integer
rounding need not converge along the sequence of thresholds. -/
theorem er_rounded (c critical C : ℝ) (k : ℕ → ℝ)
    (c_pos : 0 < c) (above : c < critical) (root : degreeRate c critical = 1)
    (bounded : ∀ᶠ m in atTop, |k m - (c * Real.log (m : ℝ) +
      (1 / (2 * Real.log (critical / c))) * Real.log (Real.log (m : ℝ)))| ≤ C) :
    Tendsto (fun m => erProbability m critical (k m) -
      Real.exp (-((m:ℝ) * binTail (m-1) (critical * Real.log (m:ℝ) / m) (k m))))
      atTop (nhds 0) := by
  let p (m : ℕ) := critical * log m / m
  let q (m : ℕ) := binTail (m-1) (p m) (k m)
  let r (m : ℕ) := positiveDegrees m (p m) (k m)
  have ha := c_pos.trans above
  have p0 : Tendsto p atTop (𝓝 0) := small_probability _
  have valid : ∀ᶠ m in atTop, p m ∈ Set.Icc 0 1 := within_valid _ ha.le
  have qpos : ∀ᶠ m in atTop, 0 ≤ q m :=
    valid.mono (fun m h => binTail_nonneg _ _ _ h)
  obtain ⟨_,B,_,hB,est⟩ := degree_window_boundary _ k c critical _ c_pos above root
    size_m_one ⟨C,bounded⟩ rfl
  have bound : ∀ᶠ m : ℕ in atTop, (m:ℝ) * q m ≤ B := est.mono (fun _ h => h.2)
  have q0 : Tendsto q atTop (𝓝 0) := by
    refine squeeze_zero' qpos ?_ (tendsto_const_nhds.div_atTop
      tendsto_natCast_atTop_atTop (a := B))
    filter_upwards [bound,tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0:ℝ))]
      with m h hm
    exact (le_div_iff₀ hm).mpr (by rwa [mul_comm])
  have poisson : Tendsto (fun m : ℕ => exp (-((m:ℝ)*q m)) - (1-q m)^m) atTop (𝓝 0) := by
    have h := (q0.const_mul B).div (tendsto_const_nhds.sub q0) (by norm_num : (1:ℝ)-0 ≠ 0)
    rw [mul_zero,zero_div] at h
    refine squeeze_zero' ?_ ?_ h
    · filter_upwards [qpos,q0.eventually (gt_mem_nhds zero_lt_one)] with m hp hu
      exact (poisson_error m (q m) hp hu).1
    · filter_upwards [qpos,q0.eventually (gt_mem_nhds zero_lt_one),bound] with m hp hu h
      exact (poisson_error m (q m) hp hu).2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h hp) (sub_pos.mpr hu).le)
  have dep : Tendsto (fun m => r m - (1-q m)^m) atTop (𝓝 0) := by
    have h := (p0.const_mul (B^2)).div (tendsto_const_nhds.sub p0) (by norm_num : (1:ℝ)-0 ≠ 0)
    rw [mul_zero,zero_div] at h
    have err : ∀ᶠ m in atTop,
        r m - (1-q m)^m ∈ Set.Icc 0 (B^2*p m/(1-p m)) := by
      filter_upwards [valid,p0.eventually (gt_mem_nhds zero_lt_one),bound] with m hp hu h
      exact dependence_error m _ _ B hp.1 hu h
    exact squeeze_zero' (err.mono fun _ e => e.1) (err.mono fun _ e => e.2) h
  have cuts : Tendsto (fun m => r m - erProbability m critical (k m)) atTop (𝓝 0) := by
    have multi := (single_region critical ha).many ha k c critical c_pos above root le_rfl
      (window_ratio c _ C k bounded)
    refine squeeze_zero' ?_ ?_ multi
    · filter_upwards [valid,eventually_ge_atTop 2] with m hp hm
      exact (larger_cuts_error m critical (k m) hm hp).1
    · filter_upwards [valid,eventually_ge_atTop 2] with m hp hm
      exact (larger_cuts_error m critical (k m) hm hp).2
  have h := (dep.sub poisson).sub cuts
  rw [sub_zero,sub_zero] at h
  apply h.congr
  intro m
  change (r m - (1-q m)^m - (exp (-((m:ℝ)*q m)) - (1-q m)^m)) -
      (r m - erProbability m critical (k m)) =
    erProbability m critical (k m) - exp (-((m:ℝ)*q m))
  ring

end ClusterCuts
