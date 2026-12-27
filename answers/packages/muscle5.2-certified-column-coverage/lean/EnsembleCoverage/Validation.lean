module

public import EnsembleCoverage.Defs


@[expose] public section

/-!
# Exact zero-discovery validation

The frozen observed set can be arbitrary.  There is no model for MUSCLE's
deterministic alignment procedure and no assumption that guide-stratum outputs
are independent.  The sampling law is the uniform product law proved in Defs.
-/

namespace EnsembleCoverage

open scoped BigOperators Classical

noncomputable section

variable {Column Seed Stratum : Type*}
  [DecidableEq Column] [Fintype Seed] [Nonempty Seed]

/-- Exact false-pass probability for one guide stratum. -/
theorem zero_discovery_probability
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (h : Stratum) (m : ℕ) :
    probability (fun batch : Batch Seed m =>
      ∀ i, output h (batch i) ⊆ seen) = (1 - risk output seen h) ^ m := by
  rw [iid_probability_all m (fun seed => output h seed ⊆ seen)]
  have hc : probability (fun seed => output h seed ⊆ seen) =
      1 - risk output seen h := by
    simpa only [not_not, risk] using
      probability_compl (fun seed => ¬ output h seed ⊆ seen)
  rw [hc]

/-- The actual all-stratum pass event also has an exact iid-seed law.  This
uses the union-discovery probability, not independence between guide strata. -/
theorem all_strata_pass_probability
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (m : ℕ) :
    probability (fun batch : Batch Seed m => Passes output seen batch) =
      (1 - probability (fun seed => ∃ h, ¬ output h seed ⊆ seen)) ^ m := by
  change probability (fun batch : Batch Seed m =>
    ∀ i, ∀ h, output h (batch i) ⊆ seen) = _
  rw [iid_probability_all m (fun seed => ∀ h, output h seed ⊆ seen)]
  have hc : probability (fun seed => ∀ h, output h seed ⊆ seen) =
      1 - probability (fun seed => ∃ h, ¬ output h seed ⊆ seen) := by
    simpa only [not_exists, not_not] using
      probability_compl (fun seed => ∃ h, ¬ output h seed ⊆ seen)
  rw [hc]

/-- A bad stratum alone bounds the probability that every stratum passes.
There is no multiplicative factor equal to the number of guide strata. -/
theorem passes_le_bad_stratum
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (ε : ℚ) (m : ℕ) (hbad : Unsafe output seen ε) :
    probability (fun batch : Batch Seed m => Passes output seen batch) ≤
      (1 - ε) ^ m := by
  obtain ⟨h, hh⟩ := hbad
  calc
    probability (fun batch : Batch Seed m => Passes output seen batch) ≤
        probability (fun batch : Batch Seed m =>
          ∀ i, output h (batch i) ⊆ seen) := by
      apply probability_mono
      intro batch hb i
      exact hb i h
    _ = (1 - risk output seen h) ^ m :=
      zero_discovery_probability output seen h m
    _ ≤ (1 - ε) ^ m := by
      apply pow_le_pow_left₀ (sub_nonneg.mpr (risk_le_one output seen h))
      linarith

/-- The single-epoch bad acceptance bound is derived from the actual iid seed
law.  It is not supplied as a calibration assumption. -/
theorem one_epoch_bad_bound
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (ε : ℚ) (hε : ε ≤ 1) (m : ℕ) :
    probability (fun batch : Batch Seed m =>
      Passes output seen batch ∧ Unsafe output seen ε) ≤ (1 - ε) ^ m := by
  by_cases hu : Unsafe output seen ε
  · simpa only [hu, and_true] using
      passes_le_bad_stratum output seen ε m hu
  · have hp : probability (fun batch : Batch Seed m =>
        Passes output seen batch ∧ Unsafe output seen ε) = 0 := by
      simp [probability, uniformAverage, hu]
    rw [hp]
    exact pow_nonneg (sub_nonneg.mpr hε) m

/-- One composite seed generates a complete guide cycle.  Its merged output
contains every literal column from every guide stratum. -/
def mergedOutput [Fintype Stratum]
    (output : Stratum → Seed → Finset Column) : Unit → Seed → Finset Column :=
  fun _ seed => Finset.univ.biUnion (fun h : Stratum => output h seed)

def unionRisk (output : Stratum → Seed → Finset Column)
    (seen : Finset Column) : ℚ :=
  probability (fun seed => ∃ h, ¬ output h seed ⊆ seen)

theorem merged_subset_iff [Fintype Stratum]
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (u : Unit) (seed : Seed) :
    mergedOutput output u seed ⊆ seen ↔ ∀ h, output h seed ⊆ seen := by
  constructor
  · intro hs h column hc
    exact hs (Finset.mem_biUnion.mpr ⟨h, Finset.mem_univ h, hc⟩)
  · intro hs column hc
    obtain ⟨h, _, hc⟩ := Finset.mem_biUnion.mp hc
    exact hs h hc

theorem passes_merged_iff [Fintype Stratum]
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    {m : ℕ} (batch : Batch Seed m) :
    Passes (mergedOutput output) seen batch ↔ Passes output seen batch := by
  constructor
  · intro hp i h
    exact (merged_subset_iff output seen () (batch i)).mp (hp i ()) h
  · intro hp i u
    exact (merged_subset_iff output seen u (batch i)).mpr (hp i)

theorem risk_merged [Fintype Stratum]
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (u : Unit) : risk (mergedOutput output) seen u = unionRisk output seen := by
  unfold risk unionRisk
  congr 1
  funext seed
  apply propext
  simp only [merged_subset_iff, not_forall]

theorem stratum_risk_le_union
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (h : Stratum) : risk output seen h ≤ unionRisk output seen := by
  apply probability_mono
  intro seed hs
  exact ⟨h, hs⟩

theorem unsafe_merged_iff [Fintype Stratum]
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (ε : ℚ) :
    Unsafe (mergedOutput output) seen ε ↔ ε < unionRisk output seen := by
  constructor
  · rintro ⟨u, hu⟩
    simpa only [risk_merged] using hu
  · intro hu
    refine ⟨(), ?_⟩
    simpa only [risk_merged] using hu

/-- Same pass condition, stronger target: a complete next guide cycle contains
no unseen column with probability at least `1-ε`. -/
theorem one_epoch_union_bad_bound [Fintype Stratum]
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (ε : ℚ) (hε : ε ≤ 1) (m : ℕ) :
    probability (fun batch : Batch Seed m =>
      Passes output seen batch ∧ ε < unionRisk output seen) ≤ (1 - ε) ^ m := by
  simpa only [passes_merged_iff, unsafe_merged_iff] using
    one_epoch_bad_bound (mergedOutput output) seen ε hε m

end

end EnsembleCoverage
