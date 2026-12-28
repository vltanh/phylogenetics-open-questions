module

public import ConfidenceNetworks.Uniform

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

theorem peak_le {S : Finset (Fin p)} (hs : S.Nonempty) (x : Fin p → ℝ) (q : ℝ) :
    peak S x ≤ q ↔ ∀ j ∈ S, x j ≤ q := by
  rw [peak, csSup_le_iff (S.finite_toSet.image x).bddAbove ((coe_nonempty.mpr hs).image _)]
  simp

theorem peak_at {S : Finset (Fin p)} (hs : S.Nonempty) (x : Fin p → ℝ) :
    ∃ j ∈ S, peak S x = x j := by
  obtain ⟨i, hi, hm⟩ := exists_max_image _ x hs
  exact ⟨i, hi, le_antisymm ((peak_le hs x _).mpr hm) ((peak_le hs x _).mp le_rfl _ hi)⟩

theorem peak_nonneg {S : Finset (Fin p)} (hs : S.Nonempty) {x : Fin p → ℝ}
    (hx : ∀ j ∈ S, 0 ≤ x j) : 0 ≤ peak S x := by
  obtain ⟨j, hj, he⟩ := peak_at hs x
  exact he.symm ▸ hx j hj

theorem peak_measurable {S : Finset (Fin p)} (hs : S.Nonempty) : Measurable (peak S) := by
  apply measurable_of_Iic
  intro t
  simp only [Set.preimage, Set.mem_Iic, peak_le hs, Set.ofPred_forall]
  exact S.measurableSet_biInter fun j _ => measurableSet_le (measurable_pi_apply j) measurable_const

theorem peak_no_atom {μ : Measure Ω} {x : Ω → Fin p → ℝ} {S : Finset (Fin p)}
    (hs : S.Nonempty) (hx : ∀ j ∈ S, ∀ t, μ {ω | x ω j = t} = 0) (t : ℝ) :
    μ {ω | peak S (x ω) = t} = 0 := by
  refine measure_mono_null ?_ ((measure_biUnion_null_iff S.finite_toSet.countable
    (s := fun j => {ω | x ω j = t})).mpr (fun i hi => hx i hi t))
  intro ω hω
  obtain ⟨j, hj, he⟩ := peak_at hs (x ω)
  exact Set.mem_biUnion hj (he.symm.trans hω)

theorem peak_accepts {S : Finset (Fin p)} (hs : S.Nonempty) (x : Fin n → ℝ)
    (y : Fin p → ℝ) (k : Fin (n+1)) :
    accepts x (peak S y) k ↔ ∀ j ∈ S, accepts x (y j) k := by
  by_cases h : n ≤ k.val
  · simp [accepts, h]
  · simp [accepts, h, peak_le hs]

theorem peak_coverage {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → Readings n p} (hU : Sample μ U) {S : Finset (Fin p)}
    (hs : S.Nonempty) (hn : 0 < n)
    (ha : ∀ b j, j ∈ S → ∀ t, μ {ω | U ω b j = t} = 0)
    (hx : ∀ ω b j, j ∈ S → 0 ≤ U ω b j) {α : ℝ} (level : 0 < α ∧ α < 1) :
    probability μ α n (fun ω k => ∀ j ∈ S,
      accepts (fun b => peak S (U ω b)) (U ω (base hn) j) k) = 1 - α := by
  simp only [← peak_accepts hs]
  have h := hU.apply (peak_measurable hs)
  exact uniform_rank μ _ h.meas h.indep h.same hn
    (fun b => peak_no_atom hs (ha b)) (fun ω b => peak_nonneg hs (hx ω b)) α level

end ConfidenceNetworks
