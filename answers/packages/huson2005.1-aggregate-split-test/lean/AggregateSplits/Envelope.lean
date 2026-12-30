module

public import AggregateSplits.Core

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

theorem w_nonneg (x : ℝ) : 0 ≤ w x := sq_nonneg _

theorem w_mono : Monotone w := by
  intro x y h
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl h) _

@[fun_prop] theorem w_measurable : Measurable w := by unfold w; fun_prop

theorem off_mono (S : Finset E) : Monotone (fun x => offEnergy x S) :=
  fun _ _ h => sum_le_sum (fun i _ => w_mono (h i))

theorem off_total (x : E → ℝ) (S : Finset E) :
    offEnergy x S + ∑ i ∈ S, w (x i) = ∑ i, w (x i) := sum_sdiff (subset_univ _)

theorem aggregate_min (hne : family.Nonempty) (x : E → ℝ) :
    ∃ S ∈ family, aggregate family x = offEnergy x S ∧
      ∀ T ∈ family, offEnergy x S ≤ offEnergy x T := by
  obtain ⟨S, hs, hm⟩ := exists_min_image _ (offEnergy x) hne
  refine ⟨S, hs, ?_, hm⟩
  have hb : ∀ q ∈ {a | ∃ T ∈ family, offEnergy x T = a}, offEnergy x S ≤ q := by
    rintro _ ⟨T, ht, rfl⟩
    exact hm _ ht
  exact le_antisymm (csInf_le ⟨_, hb⟩ ⟨S, hs, rfl⟩) (le_csInf ⟨_, S, hs, rfl⟩ hb)

theorem aggregate_le (x : E → ℝ) {S : Finset E} (h : S ∈ family) :
    aggregate family x ≤ offEnergy x S := by
  obtain ⟨T, _, ht, hm⟩ := aggregate_min (family := family) ⟨S, h⟩ x
  exact ht.trans_le (hm S h)

theorem rejection_iff (hne : family.Nonempty) (x : E → ℝ) (t : ℝ) :
    t < aggregate family x ↔ ∀ S ∈ family, t < offEnergy x S := by
  obtain ⟨S, hs, ht, _⟩ := aggregate_min hne x
  exact ⟨fun h _ hx => h.trans_le (aggregate_le x hx), fun h => (h _ hs).trans_eq ht.symm⟩

theorem aggregate_mono (hne : family.Nonempty) : Monotone (aggregate family) := by
  intro x y h
  obtain ⟨S, hs, ht, _⟩ := aggregate_min hne y
  exact ((aggregate_le x hs).trans (off_mono S h)).trans_eq ht.symm

theorem aggregate_measurable (hne : family.Nonempty) : Measurable (aggregate family) := by
  apply measurable_of_Ioi
  intro t
  simp only [Set.preimage, Set.mem_Ioi, rejection_iff hne, Set.ofPred_forall]
  exact family.measurableSet_biInter fun S _ => measurableSet_lt measurable_const
    (show Measurable (fun x => offEnergy x S) by unfold offEnergy; fun_prop)

theorem zero_off (z μ : E → ℝ) (S : Finset E) (hz : ∀ i ∉ S, μ i = 0) :
    offEnergy (fun i => μ i + z i) S = offEnergy z S := by
  refine sum_congr rfl fun i hi => ?_
  simp only [hz i (mem_sdiff.mp hi).2, zero_add]

def fill (S : Finset E) (m : ℕ) (e : E) : ℝ := if e ∈ S then m else 0

omit [Fintype E] in
theorem fill_null {S : Finset E} (hs : S ∈ family) (m : ℕ) : NullSignal family (fill S m) :=
  ⟨fun i => by unfold fill; split <;> positivity, S, hs, fun i hi => by simp [fill, hi]⟩

theorem saturation {S : Finset E} (hs : S ∈ family) (hc : DistinctCompletions family)
    (t : ℝ) :
    (⋃ m : ℕ, {z : E → ℝ | t < aggregate family (fun i => fill S m i + z i)}) =
      {z | t < offEnergy z S} := by
  ext z
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
    exact (lt_of_lt_of_le hm (aggregate_le _ hs)).trans_eq
      (zero_off z (fill S m) S (fun i hi => by simp [fill, hi]))
  · intro hz
    have hx : ∀ᶠ m : ℕ in atTop, ∀ i, t < ((m : ℝ) + z i)^2 ∧ 0 ≤ (m : ℝ) + z i := by
      refine eventually_all.mpr fun i => ?_
      obtain ⟨k, hk⟩ := exists_nat_gt (max 0 t + 1 - z i)
      filter_upwards [eventually_ge_atTop k] with m hm
      have hkm : (k : ℝ) ≤ m := by exact_mod_cast hm
      have h1 : 1 < (m : ℝ) + z i := by linarith [le_max_left (0:ℝ) t]
      have h2 : t < (m : ℝ) + z i := by linarith [le_max_right (0:ℝ) t]
      exact ⟨by nlinarith, by linarith⟩
    obtain ⟨m, hm⟩ := hx.exists
    refine Set.mem_iUnion.mpr ⟨m, (rejection_iff (family := family) ⟨S, hs⟩ _ t).mpr ?_⟩
    intro T ht
    by_cases h : S ⊆ T
    · rw [← hc _ hs _ ht h, zero_off z (fill S m) S (fun i hi => by simp [fill, hi])]
      exact hz
    obtain ⟨i, hi, hni⟩ := Finset.not_subset.mp h
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun i => w (fill S m i + z i))
      (fun _ _ => w_nonneg _) (mem_sdiff.mpr ⟨mem_univ i, hni⟩))
    simpa only [w, fill, ite_eq_left hi, max_eq_right (hm i).2] using (hm i).1

theorem null_envelope {E : Type*} [Fintype E] [DecidableEq E]
    (family : CompletionFamily E) (hne : family.Nonempty) (hc : DistinctCompletions family)
    (law : Measure (E → ℝ)) [IsProbabilityMeasure law] (t : ℝ) :
    sSup {r | ∃ μ : E → ℝ, NullSignal family μ ∧
        prob law {z | t < aggregate family (fun e => μ e + z e)} = r} =
      sSup {r | ∃ S ∈ family, prob law {z | t < offEnergy z S} = r} := by
  let A := {r | ∃ μ : E → ℝ, NullSignal family μ ∧
    prob law {z | t < aggregate family (fun e => μ e + z e)} = r}
  let B := {r | ∃ S ∈ family, prob law {z | t < offEnergy z S} = r}
  obtain ⟨T, ht⟩ := hne
  have hA : A.Nonempty := ⟨_, _, fill_null ht 0, rfl⟩
  have hB : B.Nonempty := ⟨_, T, ht, rfl⟩
  have bA : BddAbove A := by
    refine ⟨1, ?_⟩
    rintro _ ⟨_, _, rfl⟩
    exact measureReal_le_one
  have bB : BddAbove B := by
    refine ⟨1, ?_⟩
    rintro _ ⟨_, _, rfl⟩
    exact measureReal_le_one
  change sSup A = sSup B
  apply le_antisymm
  · apply csSup_le hA
    rintro _ ⟨μ, ⟨_, S, hs, ho⟩, rfl⟩
    refine le_trans ?_ (le_csSup bB ⟨S, hs, rfl⟩)
    refine measureReal_mono ?_
    exact fun z hz => (lt_of_lt_of_le hz (aggregate_le _ hs)).trans_eq (zero_off z μ S ho)
  · apply csSup_le hB
    rintro _ ⟨S, hs, rfl⟩
    have hm : Monotone (fun m : ℕ =>
        {z : E → ℝ | t < aggregate family (fun i => fill S m i + z i)}) := by
      intro m n hmn z hz
      refine lt_of_lt_of_le hz (aggregate_mono (family := family) ⟨T, ht⟩ ?_)
      intro i
      dsimp only [fill]
      split <;> simp [hmn]
    rw [prob, ← saturation hs hc t, hm.measure_iUnion, ENNReal.toReal_iSup
      (fun _ => measure_ne_top _ _)]
    exact ciSup_le fun m => le_csSup bA ⟨_, fill_null hs m, rfl⟩

end AggregateSplits
