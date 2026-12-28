module

public import ConfidenceNetworks.Fair

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

instance unitLaw_prob : IsProbabilityMeasure unitLaw where
  measure_univ := by simp [unitLaw, Real.volume_Icc]

def bitEvent (a : ℝ) (b : Bool) := if b then Set.Iic a else Set.Ioi a

theorem bit_event_iff (x a : ℝ) (b : Bool) : x ∈ bitEvent a b ↔ decide (x ≤ a) = b := by
  cases b <;> simp [bitEvent]

theorem bit_measurable (a : ℝ) (b : Bool) : MeasurableSet (bitEvent a b) := by
  cases b <;> simp [bitEvent]

theorem bit_law (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (b : Bool) :
    unitLaw.real (bitEvent a b) = bitMass a b := by
  have h1 : unitLaw.real (Set.Iic a) = a := by
    rw [measureReal_def, unitLaw, Measure.restrict_apply measurableSet_Iic,
      show Set.Iic a ∩ Set.Icc (0:ℝ) 1 = Set.Icc 0 a by
        ext x
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ha.2⟩⟩,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ha.1]
  cases b
  · change unitLaw.real (Set.Ioi a) = 1 - a
    rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, h1]
  · exact h1

variable {A : Type*}

theorem site_randomization (f : A → ℝ → ℝ) (x : Fin n → A)
    (θ L H : ℝ) (ht : 0 ≤ θ) (hb : ∀ a, 0 ≤ f a θ ∧ f a θ ≤ 1) :
    acceptsSite f x θ L H = conditionalSite f x θ L H := by
  let V (b : Fin n → Bool) := Set.univ.pi (fun i => bitEvent (f (x i) θ) (b i))
  let U (b : Fin n → Bool) := (spread n (heads b)) ⁻¹' Set.Ioc L H
  let E (b : Fin n → Bool) := V b ×ˢ U b
  have hV (b) : MeasurableSet (V b) := MeasurableSet.univ_pi (fun i => bit_measurable _ _)
  have hU (b) : MeasurableSet (U b) := by
    have m : Measurable (spread n (heads b)) := by unfold spread; fun_prop
    exact m measurableSet_Ioc
  have hv (v : Fin n → ℝ) (b) : v ∈ V b ↔ siteWord f x v θ = b := by
    unfold V
    rw [ Set.mem_univ_pi, funext_iff]
    exact forall_congr' fun i => bit_event_iff _ _ _
  have he : {u : (Fin n → ℝ) × ℝ | θ ∈ siteInterval f x u.1 u.2 L H} = ⋃ b, E b := by
    ext u
    simp only [siteInterval, Set.mem_ofPred_eq, ht, true_and, Set.mem_iUnion, E, Set.mem_prod, hv]
    exact ⟨fun h => ⟨_, rfl, h⟩, by rintro ⟨b, rfl, h⟩; exact h⟩
  have hd : Pairwise (fun a b => Disjoint (E a) (E b)) := fun a b hab =>
    Set.disjoint_left.mpr fun u ha hb' => hab (((hv u.1 a).mp ha.1).symm.trans ((hv u.1 b).mp hb'.1))
  have : IsProbabilityMeasure (lottery n) := by unfold lottery; infer_instance
  rw [acceptsSite, he, measureReal_iUnion_fintype hd (fun b => (hV b).prod (hU b))]
  refine sum_congr rfl fun b _ => ?_
  unfold lottery E
  rw [measureReal_prod_prod]
  congr 1
  · unfold V
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    exact prod_congr rfl fun i _ => bit_law _ (hb _) (b i)
  · rw [unitLaw, measureReal_def, Measure.restrict_apply (hU b), Set.inter_comm]
    rfl

end ConfidenceNetworks
