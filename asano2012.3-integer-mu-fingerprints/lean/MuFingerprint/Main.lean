module

public import MuFingerprint.Paths
public import MuFingerprint.Collision
public import MuFingerprint.Distance

@[expose] public section

namespace MuFingerprint

open scoped BigOperators

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Theorem 5.1(a): actual scalar graph DP equals the vector-hash specification. -/
theorem computedSketches_eq {n Q t : ℕ} (N : Network α n)
    (W : Fin t → Sample α Q) :
    computedSketches N W = (vectors N).map (fun v => fingerprint v W) := by
  rw [vectors, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i _
  funext j
  exact eval_eq_linearHash N (fun a => ((W j a).val : ℤ)) i

theorem computedDistance_eq {m n Q t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) : computedDistance N N' W = estimatedDistance N N' W := by
  simp only [computedDistance, estimatedDistance, computedSketches_eq]

/-- Theorem 5.1(b): no choice of integer weights overestimates the distance. -/
theorem computed_le_true {m n Q t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) : computedDistance N N' W ≤ muDistance N N' := by
  rw [computedDistance_eq]
  exact estimate_le_true N N' W

theorem exists_joint_index {m n : ℕ} (N : Network α m) (N' : Network α n)
    {v : Vector α} (hv : v ∈ vectors N ∨ v ∈ vectors N') :
    ∃ i : Fin (m + n), jointFamily N N' i = v := by
  rcases hv with hv | hv
  · rcases Multiset.mem_map.mp hv with ⟨i, _, hi⟩
    exact ⟨Fin.castAdd n i, by simpa [jointFamily] using hi⟩
  · rcases Multiset.mem_map.mp hv with ⟨i, _, hi⟩
    exact ⟨Fin.natAdd m i, by simpa [jointFamily] using hi⟩

/-- Theorem 5.1(c): collision-free graph samples give the exact distance. -/
theorem exact_of_not_bad {m n Q t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) (hW : W ∉ badSamples Q t (jointFamily N N')) :
    computedDistance N N' W = muDistance N N' := by
  rw [computedDistance_eq]
  apply distance_map_eq_of_injOn
  intro v hv u hu heq
  obtain ⟨i, hi⟩ := exists_joint_index N N' hv
  obtain ⟨j, hj⟩ := exists_joint_index N N' hu
  have h := collision_free_of_not_bad (jointFamily N N') W hW i j
  simpa [hi, hj] using h (by simpa [hi, hj] using heq)

theorem failure_subset_bad {m n : ℕ} (N : Network α m) (N' : Network α n)
    (Q t : ℕ) : failureSamples N N' Q t ⊆ badSamples Q t (jointFamily N N') := by
  intro W hW
  by_contra hbad
  have h := exact_of_not_bad N N' W hbad
  rw [computedDistance_eq] at h
  exact (Finset.mem_filter.mp hW).2 h

/-- Theorem 5.1(d): exact finite counting statement behind the error probability. -/
theorem network_failure_count {m n : ℕ} (N : Network α m) (N' : Network α n)
    (Q t : ℕ) :
    (failureSamples N N' Q t).card * Q ^ t ≤
      (m + n).choose 2 * (Q ^ Fintype.card α) ^ t := by
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card (failure_subset_bad N N' Q t))).trans
    (bad_sample_count Q t (jointFamily N N'))

/-- Theorem 5.1(d), read as a probability under independent uniform weights.
The denominator is the complete finite space of all t independent samples. -/
theorem network_failure_probability {m n : ℕ} (N : Network α m) (N' : Network α n)
    (Q t : ℕ) (hQ : 0 < Q) :
    ((failureSamples N N' Q t).card : ℚ) /
        ((Q ^ Fintype.card α) ^ t : ℕ) ≤
      ((m + n).choose 2 : ℚ) / (Q ^ t : ℕ) := by
  have htotal : (0 : ℚ) < ((Q ^ Fintype.card α) ^ t : ℕ) := by positivity
  have hpower : (0 : ℚ) < (Q ^ t : ℕ) := by positivity
  apply (div_le_div_iff₀ htotal hpower).mpr
  exact_mod_cast network_failure_count N N' Q t

/-- Theorem 5.1(e): additional coordinates monotonically improve the answer. -/
theorem computed_refines {m n Q s t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) (ρ : Fin s → Fin t) :
    computedDistance N N' (fun j => W (ρ j)) ≤ computedDistance N N' W := by
  simp only [computedDistance_eq]
  exact estimate_refines N N' W ρ

end MuFingerprint
