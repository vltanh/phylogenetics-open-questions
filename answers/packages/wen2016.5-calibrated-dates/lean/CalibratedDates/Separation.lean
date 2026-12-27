module

public import CalibratedDates.Orientation

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace CalibratedDates

open MeasureTheory ProbabilityTheory Real

variable {p : Gall} {x y : Network} {K : Set Network}

private theorem numerator_continuous (j : Pair) (s : ℕ) :
    Continuous (fun t => signal (decode t) j s) := by
  cases j <;> simp only [signal,affineMoment,splitChance,stamp,decode] <;> fun_prop

private theorem expression_continuous {L : Set (Fin 6 → ℝ)}
    (hL : ∀ t ∈ L, Allowed (decode t)) (g : (Fin 6 → ℝ) → ℝ)
    (hg : Continuous g) (s : ℕ) (f : (Fin 6 → ℝ) → ℝ)
    (he : ∀ t ∈ L, (1+s*(decode t).compression)*f t = g t) :
    ContinuousOn f L := by
  let q (t : Fin 6 → ℝ) := 1+s*(decode t).compression
  have hq : Continuous q := by unfold q decode; fun_prop
  have hp : ∀ t ∈ L, q t ≠ 0 := by
    intro t ht
    have := (hL t ht).factor
    unfold q
    positivity
  apply (hg.continuousOn.div hq.continuousOn hp).congr
  intro t ht
  exact (eq_div_iff (hp t ht)).mpr ((mul_comm _ _).trans (he t ht))

theorem signature_continuous (hK : ∀ x ∈ K, legal x) : ContinuousOn signature K := by
  apply continuousOn_pi.mpr
  rintro (_ | ⟨i,b⟩)
  · exact continuousOn_const
  apply continuousOn_prod_of_discrete_left.mpr
  intro h
  let L := {t : Fin 6 → ℝ | (h,t) ∈ K}
  have hL : ∀ t ∈ L, Allowed (decode t) := fun t ht => hK (h,t) ht
  have hm (j : Pair) : ContinuousOn (fun t => moment (decode t) j (order b)) L :=
    expression_continuous hL _ (numerator_continuous j _) (order b) _
      (fun t ht => moment_formula (hL t ht) j _)
  by_cases hi : i.2 = true
  · by_cases hj : i.1 = h
    · simpa only [signature,marginal,hi,hj,ite_true,moment] using hm .both
    · simp only [signature,marginal,hi,ite_true,ite_eq_right hj]
      exact expression_continuous hL (fun _ => 1) continuous_const (order b) _
        (fun t ht => by
          simpa only [stamp,mul_zero,exp_zero,one_pow] using
            meet_transform (hL t ht).factor (le_refl 0) (order b))
  · simpa only [signature,marginal,ite_eq_right hi,moment] using hm (role h i.1)

theorem separated (hk : IsCompact K) (hK : ∀ x ∈ K, legal x)
    (hx : x ∈ K) {U : Set Network} (hu : IsOpen U) (hxu : x ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ K, (∀ j, |signature y j - signature x j| < ε) → y ∈ U := by
  have hc : IsClosed (signature '' (K \ U)) :=
    ((hk.diff hu).image_of_continuousOn
      ((signature_continuous hK).mono Set.sdiff_subset)).isClosed
  have hn : signature x ∉ signature '' (K \ U) := by
    rintro ⟨y,⟨hy,hv⟩,he⟩
    exact hv ((network_unique (hK _ hy) (hK _ hx) he).symm ▸ hxu)
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hc.isOpen_compl (signature x) hn
  refine ⟨ε,hε,fun y hy hg => ?_⟩
  by_contra hno
  have hd : dist (signature y) (signature x) < ε :=
    (dist_pi_lt_iff hε).mpr (fun j => by simpa only [Real.dist_eq] using hg j)
  exact he (Metric.mem_ball.mpr hd) ⟨y,⟨hy,hno⟩,rfl⟩

end CalibratedDates
