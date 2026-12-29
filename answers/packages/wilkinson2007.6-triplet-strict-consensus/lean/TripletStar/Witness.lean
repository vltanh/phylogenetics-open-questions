module

public import TripletStar.Criterion

public section
namespace TripletStar
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

theorem full_witness (u : Candidate) (hu : u.full) :
    u.value profile = 40 ↔ sameClusters u (binary witness) := by
  constructor
  · intro hs
    have hs' : retainedScore u.tree u.keep = 40 := (retained_profile_identity _ _).symm.trans hs
    have lo := retainedScore_le_base u.tree u.keep hu.2
    have hi := fitScore_le_40 _ hu.1 hu.2
    have ht := optimizer_unique_topology u.tree hu.1 hu.2 (by omega)
    intro F hf
    constructor
    · exact fun h => ⟨(ht F hf).mp h.1, rfl⟩
    intro hw
    exact retained_optimizer_forced _ _ hu.1 hu.2 hs' F ((witness_clades F hf).mp hw.1)
  · intro ht
    rw [cluster_value _ _ _ ht, binary_value _ _ witness_valid.1 witness_valid.2]
    exact witness_score

theorem witness_gap (k : Nat) (u : Candidate) (hu : u.full) (hne : ¬ sameClusters u (binary witness)) :
    u.value (repeatedProfile k) ≤ k * 39 := by
  have lo : u.value profile ≠ 40 := fun h => hne ((full_witness _ hu).mp h)
  have hi := full_upper profile u hu
  change u.value profile ≤ fitScore u.tree at hi
  have h := fitScore_le_40 _ hu.1 hu.2
  have small : u.value profile ≤ 39 := by omega
  change retainedProfileScore profile u.tree u.keep ≤ 39 at small
  rw [retained_profile_identity] at small
  unfold Candidate.value
  rw [retained_repeated_score]
  exact Nat.mul_le_mul_left _ small

theorem witness_stability (k R : Nat) : Stable (repeatedProfile k) witness R ↔ R < k := by
  have hv : (binary inputA).full := inputs_valid inputA (by decide)
  have he : (binary inputA).value (repeatedProfile k) = k * 39 := by
    rw [binary_value _ inputA hv.1 hv.2, repeated_score]
    have h := input_scores
    simp only [profile, List.map_cons, List.cons.injEq] at h
    rw [h.1]
  have hne : ¬ sameClusters (binary inputA) (binary witness) := by
    intro h
    have hc := (h 61 (by decide)).mpr ⟨by decide, rfl⟩
    exact unsupported_triplet _ (by decide : inputA ∈ profile)
      (retained_implies_display inputA (fun _ => true) hv.2 _ ⟨61, hc.1, hc.2, by decide⟩)
  rw [gap_radius _ _ inputA _ _ hv he hne (witness_gap k),
    binary_value _ _ witness_valid.1 witness_valid.2, (repeated_maximum k).1]
  omega

theorem witness_repeated (k : Nat) (hk : 0 < k) :
    (∀ t ∈ repeatedProfile k, Valid t ∧ Proper t ∧ leaves t = 63 ∧ Contradicts t) ∧
    (binary witness).optimal (repeatedProfile k) ∧
    (∀ u : Candidate, u.full → (u.optimal (repeatedProfile k) ↔ sameClusters u (binary witness))) ∧
    allStar (repeatedProfile k) (0, 2, 1) := by
  have ho : (binary witness).optimal (repeatedProfile k) := by
    apply (binary_optimal _ _ witness_valid.1 witness_valid.2).mpr
    intro v hv hf
    rw [(repeated_maximum k).1]
    exact (repeated_maximum k).2 v hv hf
  have equiv : ∀ u : Candidate, u.full →
      (u.optimal (repeatedProfile k) ↔ sameClusters u (binary witness)) := by
    intro u hu
    constructor
    · intro hm
      exact (witness_stability k 0).mpr hk (fun _ => 0) (fun _ _ => Nat.le_refl _) _ hu
        (Nat.add_le_add_right (hm.2 (binary witness) ho.1) 0)
    · intro ht
      refine ⟨hu, ?_⟩
      intro v hv
      rw [cluster_value _ _ _ ht]
      exact ho.2 _ hv
  refine ⟨?_, ho, equiv, 61, ?_, by decide⟩
  · intro t ht
    obtain ⟨s, hs, h⟩ := List.mem_flatten.mp ht
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs
    obtain ⟨hv, hp, hf⟩ := profile_facts.1.1 _ h
    exact ⟨hv, hp, hf, profile_facts.2.1 _ h⟩
  · intro v hv
    exact ((equiv v hv.1).mp hv 61 (by decide)).mpr ⟨by decide, rfl⟩

theorem witness_losses : ((List.finRange 16).map contractionScore) =
    [0, 8, 20, 22, 24, 28, 32, 34, 18, 24, 32, 34, 30, 34, 38, 40] := by decide +kernel

end TripletStar
