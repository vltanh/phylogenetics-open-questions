module

public import SpectralRecovery.Parameters
public import SpectralRecovery.Run

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Kernel History MeasureTheory Set

variable {E : Type*} [Fintype E]

theorem total_seed (h : E) : total (initial h) = 1 := by
  have hh (i : E) : (∑ j : E, initial h i j) = if i = h then 1 else 0 := by
    by_cases hi : i = h <;> simp [initial,hi]
  simp [total, hh]

theorem total_supported (P : PairState E) (e : E) (hs : Supported {e} P) :
    total P = P e e := by
  unfold total
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ _)]
  · exact Finset.sum_eq_single_of_mem e (Finset.mem_univ _)
      (fun j _ hj => hs e j (Or.inr (by simpa using hj)))
  exact fun i _ hi => Finset.sum_eq_zero
    (fun j _ => hs i j (Or.inl (by simpa using hi)))

theorem event_total (a : Event E) (ha : a.Good) (P : PairState E) :
    total (push P a.route) = total P := by
  have hk (i j : E) : (∑ u, ∑ v, a.route i j u v) = 1 := by
    cases a with
    | split c l r γ ρ => exact split_kernel_total c l r i j γ ρ ha.1
    | join C p => exact merge_kernel_total C p i j
  let f : (E × E) → (E × E) → ℝ := fun uv ij => P ij.1 ij.2 * a.route ij.1 ij.2 uv.1 uv.2
  have h : (∑ u, ∑ v, ∑ i, ∑ j, P i j * a.route i j u v) =
      ∑ i, ∑ j, ∑ u, ∑ v, P i j * a.route i j u v := by
    have hcomm := Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := f)
    simpa only [Fintype.sum_prod_type, f] using hcomm
  unfold total push
  rw [h]
  simp_rw [← Finset.mul_sum, hk, mul_one]

theorem total_lost (k : E → ℝ) (s : ℝ) (P : PairState E) :
    total P - total (survive k s P) = ∑ i, (P i i - P i i * Real.exp (-k i*s)) := by
  rw [total, total, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [survive]
  intro j _ hj
  simp [survive,Ne.symm hj]

theorem shifted_formula (r c p : ℝ) :
    shifted r c p = fun x => r * p * Real.exp (r*c) * Real.exp (-r*x) := by
  funext x
  exact absolute_density_term r p c x

theorem shifted_integrable (r c p a : ℝ) (hr : 0 < r) :
    IntegrableOn (shifted r c p) (Ioi a) := by
  rw [shifted_formula]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) a).const_mul _

theorem shifted_tail (r c p a : ℝ) (hr : 0 < r) :
    (∫ x in Ioi a, shifted r c p x) = p * Real.exp (-r*(a-c)) := by
  rw [shifted_formula, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hr),
    show -r*(a-c) = r*c + -r*a by ring, Real.exp_add]
  field_simp

theorem epoch_integral (k : E → ℝ) (hk : ∀ i, 0 < k i) (P : PairState E)
    (p t : ℝ) (hp : p < t) :
    (∫ x in Ioo p t, epochDensity k P (x-p)) = total P - total (survive k (t-p) P) := by
  have hi (i : E) : IntegrableOn (shifted (k i) p (P i i)) (Ioo p t) :=
    (shifted_integrable _ _ _ p (hk i)).mono_set Ioo_subset_Ioi_self
  change (∫ x in Ioo p t, ∑ i, shifted (k i) p (P i i) x) = _
  rw [integral_finsetSum _ (fun i _ => hi i), total_lost]
  apply Finset.sum_congr rfl
  intro i _
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hp.le,
    ← intervalIntegral.integral_Ioi_sub_Ioi (shifted_integrable _ _ _ p (hk i)) hp.le,
    shifted_tail _ _ _ _ (hk i), shifted_tail _ _ _ _ (hk i), sub_self,
    mul_zero, Real.exp_zero, mul_one]

namespace Dated

variable (G : Dated E)

theorem pre_post_total (t : ℝ) (ht : 0 < t) :
    total (G.post t) = total (G.pre t ht) := by
  rw [G.advance t ht, step]
  split
  · rename_i ha
    exact event_total (G.event t) (G.valid t ha ht) _
  rfl

theorem inside_epoch (p x : ℝ) (hp : p ∈ ages G.birth) (hpx : p < x)
    (hgap : ∀ u ∈ ages G.birth, p < u → x < u) :
    G.hazard x = epochDensity G.rate (G.post p) (x-p) := by
  have h0 : 0 ≤ p := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact G.start i
  have hx := h0.trans_lt hpx
  have hm : x ∉ ages G.birth := fun h => (lt_irrefl x) (hgap x h hpx)
  have he : G.prev x hx = p := by
    apply le_antisymm _ (G.prev_le x hx p hp hpx)
    by_contra! hl
    exact (G.past_prev x hx).2.not_gt (hgap _ (G.past_prev x hx).1 hl)
  rw [hazard, ite_eq_left hx, G.advance x hx, step, ite_eq_right hm, pre, he]
  exact (epoch_density_from_state G.rate (G.post p) (x-p)).symm

theorem hazard_integrable : Integrable G.hazard :=
  (profile_integrable G.records G.record_valid).congr G.hazard_ae.symm

theorem hazard_nonnegative : 0 ≤ G.hazard := by
  intro t
  unfold hazard
  split
  · rename_i ht
    have hn := (evolved_invariants _ _ _ _ (G.evolved t ht.le)).1
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (G.positive i).le (hn i i))
  exact le_rfl

theorem mass_balance (t : ℝ) (ht : 0 ≤ t) :
    (∫ x in Ioi 0, G.hazard x) - (∫ x in Ioi t, G.hazard x) = 1 - total (G.post t) := by
  refine G.chronological_induction (fun u =>
    (∫ x in Ioi 0, G.hazard x) - (∫ x in Ioi u, G.hazard x) = 1 - total (G.post u)) ?_ ?_ t ht
  · rw [G.seed,total_seed,sub_self,sub_self]
  intro u hu ih
  let p := G.prev u hu
  have hm := G.past_prev u hu
  have h : (∫ x in Ioi p, G.hazard x) - (∫ x in Ioi u, G.hazard x) =
      total (G.post p) - total (G.post u) := by
    rw [intervalIntegral.integral_Ioi_sub_Ioi G.hazard_integrable.integrableOn hm.2.le,
      intervalIntegral.integral_of_le hm.2.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      G.pre_post_total u hu, pre, ← epoch_integral _ G.positive _ _ _ hm.2]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    apply G.inside_epoch p x hm.1 hx.1
    intro y hy hpy
    exact hx.2.trans_le (le_of_not_gt (fun hyu => hpy.not_ge (G.prev_le u hu y hy hyu)))
  unfold p at h
  linarith

end Dated

namespace Dated

variable (G : Dated E)

/-- `lem:run` Event conservation and the unique stem give a normalized probability density. -/
theorem probability : Integrable G.hazard ∧ 0 ≤ G.hazard ∧ (∫ x, G.hazard x) = 1 := by
  refine ⟨G.hazard_integrable,G.hazard_nonnegative,?_⟩
  let t := (ages G.birth).max' ⟨0,G.zero_age⟩
  have ha : t ∈ ages G.birth := Finset.max'_mem _ _
  have hm : ∀ u ∈ ages G.birth, u ≤ t := fun _ h => Finset.le_max' _ _ h
  have h0 := hm _ G.zero_age
  have hs : G.live t = {G.stem} := by
    ext i
    rw [Finset.mem_singleton, ← G.terminal i]
    constructor
    · intro hi
      cases hd : G.death i with
      | none => rfl
      | some d =>
          have hl := (Finset.mem_filter.mp hi).2.2 d hd
          exact (hl.not_ge (hm d (G.attached i d hd))).elim
    intro hi
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hm _ (G.birth_age i),fun _ h => by simp [hi] at h⟩
  have hs' := (evolved_invariants _ _ _ _ (G.evolved t h0)).2.1
  rw [hs] at hs'
  have htail : (∫ x in Ioi t, G.hazard x) = total (G.post t) := by
    rw [total_supported _ G.stem hs']
    have eq : EqOn G.hazard
        (shifted (G.rate G.stem) t (G.post t G.stem G.stem)) (Ioi t) := by
      intro x hx
      rw [G.inside_epoch t x ha hx (fun u hu htu => (htu.not_ge (hm u hu)).elim),
        epochDensity, Finset.sum_eq_single_of_mem G.stem (Finset.mem_univ _)]
      · rfl
      intro i _ hi
      simp [hs' i i (Or.inl (by simpa using hi))]
    rw [setIntegral_congr_fun measurableSet_Ioi eq, shifted_tail _ _ _ _ (G.positive _)]
    simp
  have hzero : (∫ x in Iic 0, G.hazard x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun x hx => by
      have hn : ¬ 0 < x := not_lt.mpr hx
      simp [hazard,hn])
  rw [← integral_add_compl measurableSet_Ioi G.hazard_integrable,
    compl_Ioi, hzero, add_zero]
  linarith [G.mass_balance t h0]

end Dated

end
end SpectralRecovery
