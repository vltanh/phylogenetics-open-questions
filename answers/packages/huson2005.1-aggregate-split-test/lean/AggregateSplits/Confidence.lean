module

public import AggregateSplits.Normal

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

theorem fixed_coverage (S : Finset E) (t : ℝ) (A : E → Set ℝ) (hm : ∀ e, MeasurableSet (A e)) :
    prob (gaussianScores E) {z | offEnergy z S ≤ t ∧ ∀ i ∈ S, z i ∈ A i} =
      (1 - prob (positiveSquareLaw (Fintype.card E - S.card)) (Set.Ioi t)) *
        ∏ i ∈ S, prob stdNormal (A i) := by
  let T := univ \ S
  let B := {y : T → ℝ | (∑ e, w (y e)) ≤ t}
  let D := Set.univ.pi (fun i : S => A i.val)
  let C := {z : E → ℝ | offEnergy z S ≤ t}
  let H := {z : E → ℝ | ∀ i ∈ S, z i ∈ A i}
  have hC : (fun (z : E → ℝ) (i : T) => z i.val) ⁻¹' B = C := by
    ext z
    simp only [Set.mem_preimage, B, C, Set.mem_ofPred_eq, offEnergy]
    rw [sum_coe_sort T (fun i => w (z i))]
  have hH : (fun (z : E → ℝ) (i : S) => z i.val) ⁻¹' D = H := by
    ext z
    simp [D, H, Set.mem_pi]
  have mB : MeasurableSet B := measurableSet_le (by fun_prop) measurable_const
  have mD : MeasurableSet D := MeasurableSet.univ_pi fun i => hm i
  have h := ((iid E).indepFun_finset T S (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2) (fun i => (coord i).measurable)
    ).measure_inter_preimage_eq_mul B D mB mD
  rw [hC, hH] at h
  have pC : prob (gaussianScores E) C =
      1 - prob (positiveSquareLaw (Fintype.card E - S.card)) (Set.Ioi t) := by
    have h' : C = {z : E → ℝ | t < offEnergy z S}ᶜ := by ext; simp [C]
    rw [h', prob, prob, ← off_law S, Measure.map_apply (by unfold offEnergy; fun_prop) measurableSet_Ioi]
    change (gaussianScores E).real _ = 1 - (gaussianScores E).real _
    rw [measureReal_compl (measurableSet_lt measurable_const
      (by unfold offEnergy; fun_prop)), probReal_univ]
    rfl
  have pH : prob (gaussianScores E) H = ∏ i ∈ S, prob stdNormal (A i) := by
    rw [← hH, prob, (restrict_scores (fun i : S => i.val) Subtype.val_injective).measure_preimage
      mD.nullMeasurableSet, gaussianScores, show D = Set.univ.pi (fun i : S => A i.val) from rfl, Measure.pi_pi, ENNReal.toReal_prod]
    exact prod_coe_sort S (fun i => prob stdNormal (A i))
  change prob (gaussianScores E) (C ∩ H) = _
  rw [← pC, ← pH, prob, h, ENNReal.toReal_mul]
  rfl

theorem clip_of_abs {μ z c : ℝ} (hμ : 0 ≤ μ) (h : |z| ≤ c) :
    μ ∈ clipped (μ + z) c := by
  obtain ⟨hl, hr⟩ := abs_le.mp h
  exact ⟨max_le hμ (by linarith), le_max_of_le_right (by linarith)⟩

theorem abs_of_clip {μ z c : ℝ} (hμ : 0 < μ) (h : μ ∈ clipped (μ + z) c) :
    |z| ≤ c := by
  obtain ⟨hl, hr⟩ := h
  have hi := (le_max_iff.mp hr).resolve_left hμ.not_ge
  exact abs_le.mpr ⟨by linarith, by linarith [(max_le_iff.mp hl).2]⟩

theorem confidence_coverage {E : Type*} [Fintype E] [DecidableEq E]
    (family : CompletionFamily E) (s : ℕ) (hu : UniformCard family s)
    (S : Finset E) (hS : S ∈ family) (μ : E → ℝ) (ho : ∀ e ∉ S, μ e = 0)
    (hi : ∀ e ∈ S, 0 ≤ μ e) (t c γ η : ℝ) (_ht : 0 < t) (hc : 0 < c)
    (cut : prob (positiveSquareLaw (Fintype.card E - s)) (Set.Ioi t) = γ)
    (interval : (2 * normalCDF c - 1)^s = 1 - η) :
    let p := prob (gaussianScores E) {z | ContainsTree family t c (fun e => μ e + z e) μ}
    (1 - γ) * (1 - η) ≤ p ∧
      ((∀ e ∈ S, 0 < μ e) → p = (1 - γ) * (1 - η)) := by
  let B := {z : E → ℝ | offEnergy z S ≤ t ∧ ∀ e ∈ S, |z e| ≤ c}
  let D := {z : E → ℝ | ContainsTree family t c (fun e => μ e + z e) μ}
  have pB : prob (gaussianScores E) B = (1 - γ) * (1 - η) := by
    have he := fixed_coverage S t (fun _ => {x : ℝ | |x| ≤ c}) (fun _ =>
      measurableSet_le (by fun_prop) measurable_const)
    have hc' : prob stdNormal {x | |x| ≤ c} = 2 * normalCDF c - 1 := abs_normal hc.le
    rw [prod_const, hu S hS, cut, hc', interval] at he
    exact he
  have hB : B ⊆ D := by
    intro z hz
    exact ⟨S, hS, (zero_off z μ S ho).trans_le hz.1, ho,
      fun i h => clip_of_abs (hi _ h) (hz.2 _ h)⟩
  refine ⟨pB.symm.trans_le (measureReal_mono hB), fun hμ => ?_⟩
  have hD : D ⊆ B := by
    rintro z ⟨T, hT, hq, h0, hc'⟩
    have he : S = T := uniform_distinct _ _ hu S hS T hT fun e he => by
      by_contra hn
      exact (hμ e he).ne' (h0 e hn)
    subst T
    rw [zero_off z μ S ho] at hq
    exact ⟨hq, fun e he => abs_of_clip (hμ e he) (hc' e he)⟩
  exact (congrArg (prob (gaussianScores E)) (Set.Subset.antisymm hD hB)).trans pB

end AggregateSplits
