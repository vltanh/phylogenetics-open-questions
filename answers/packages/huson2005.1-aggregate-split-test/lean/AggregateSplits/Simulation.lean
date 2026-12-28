module

public import AggregateSplits.Mixture

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

def upperRank (x : ι → ℝ) (i : ι) := (univ.filter fun j => x i ≤ x j).card

theorem rank_count (x : ι → ℝ) (k : ℕ) :
    (univ.filter fun i => upperRank x i ≤ k).card ≤ k := by
  let S := univ.filter fun i => upperRank x i ≤ k
  by_cases h : S.Nonempty
  · obtain ⟨i,hi,hm⟩ := exists_min_image S x h
    exact (card_le_card (show S ⊆ univ.filter (fun j => x i ≤ x j) from fun j hj =>
      mem_filter.mpr ⟨mem_univ _, hm j hj⟩)).trans (mem_filter.mp hi).2
  · change S.card ≤ k
    rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact Nat.zero_le _

theorem rank_measurable (V : Ω → ℝ) (hv : Measurable V) (i : ι) (k : ℕ) :
    MeasurableSet {z : ι → Ω | upperRank (fun j => V (z j)) i ≤ k} := by
  have hm (j : ι) : Measurable (fun z : ι → Ω => if V (z i) ≤ V (z j) then (1:ℕ) else 0) :=
    Measurable.ite (measurableSet_le (hv.comp (measurable_pi_apply i))
      (hv.comp (measurable_pi_apply j))) measurable_const measurable_const
  simp only [upperRank, card_filter]
  exact measurableSet_le (Finset.measurable_sum _ (fun i _ => hm i)) measurable_const

theorem rank_uniform [DecidableEq ι] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Ω → ℝ) (hv : Measurable V) (o : ι) (k : ℕ) :
    prob (Measure.pi (fun _ : ι => P)) {z | upperRank (fun j => V (z j)) o ≤ k} ≤
      (k:ℝ) / Fintype.card ι := by
  let ν := Measure.pi (fun _ : ι => P)
  let A := fun i : ι => {z : ι → Ω | upperRank (fun j => V (z j)) i ≤ k}
  have he (i : ι) : prob ν (A i) = prob ν (A o) := by
    let σ := Equiv.swap o i
    have hp : MeasurePreserving (fun (z : ι → Ω) j => z (σ j)) ν ν := by
      refine ⟨by fun_prop, ?_⟩
      have hi := iIndepFun_pi (μ := fun _ : ι => P) (X := fun _ => id) (fun _ => aemeasurable_id)
      have hm (j : ι) := measurePreserving_eval (fun _ : ι => P) (σ j)
      exact ((hi.precomp σ.injective).map_fun_eq_pi_map
        (fun j => (hm j).measurable.aemeasurable)).trans
        (congrArg Measure.pi (funext fun i => (hm i).map_eq))
    have ha : (fun (z : ι → Ω) j => z (σ j)) ⁻¹' A o = A i := by
      ext z
      have hσ : σ o = i := Equiv.swap_apply_left _ _
      simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, upperRank, card_filter, hσ]
      rw [Equiv.sum_comp σ (fun j => if V (z i) ≤ V (z j) then (1:ℕ) else 0)]
    rw [← ha]
    exact hp.measureReal_preimage (rank_measurable _ hv o k).nullMeasurableSet
  have hs : ∑ i, prob ν (A i) ≤ k := by
    rw [sum_prob _ _ (fun i => rank_measurable _ hv i k)]
    have hi : Integrable (fun z => ∑ i, (A i).indicator (1 : (ι → Ω) → ℝ) z) ν :=
      integrable_finsetSum _ fun i _ => (show Integrable (1 : (ι → Ω) → ℝ) ν from
        integrable_const _).indicator (rank_measurable _ hv i k)
    refine (integral_mono hi (integrable_const (k:ℝ)) ?_).trans_eq (by simp [ν])
    intro z
    simp only [A, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, sum_boole]
    exact_mod_cast rank_count (fun j => V (z j)) k
  simp_rw [he, sum_const, card_univ, nsmul_eq_mul] at hs
  rw [le_div_iff₀ (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨o⟩), mul_comm]
  exact hs

theorem simulated_bound {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (U V : Ω → ℝ)
    (hv : Measurable V) (h : ∀ z, U z ≤ V z) (o : ι) (k : ℕ) :
    prob (Measure.pi (fun _ : ι => P))
        {z | ((univ.erase o).filter (fun i => U (z o) ≤ V (z i))).card + 1 ≤ k} ≤
      (k:ℝ)/Fintype.card ι := by
  refine le_trans (measureReal_mono ?_) (rank_uniform P V hv o k)
  intro z hz
  let S := (univ.erase o).filter (fun i => U (z o) ≤ V (z i))
  have hs : (univ.filter fun j => V (z o) ≤ V (z j)) ⊆ insert o S := by
    intro j hj
    by_cases e : j = o
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨e,mem_univ _⟩,
      (h _).trans (mem_filter.mp hj).2⟩)
  exact (card_le_card hs).trans ((card_insert_le _ _).trans hz)

end AggregateSplits
