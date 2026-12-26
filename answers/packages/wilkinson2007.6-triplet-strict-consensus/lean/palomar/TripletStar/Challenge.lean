module

public import TripletStar.Defs

@[expose] public section
namespace TripletStarChallenge
open TripletStar

/- Intentional placeholders in the independent challenge only. -/
theorem maximum (t : Tree) (ht : Valid t) (hfull : leaves t = 63) :
    fitScore t ≤ 40 := by
  sorry

theorem attainment : fitScore witness = 40 := by
  sorry

theorem forced_clades (t : Tree) (ht : Valid t) (hfull : leaves t = 63) (hs : fitScore t = 40) :
    ∀ F ∈ forcedClades, HasClade t F := by
  sorry

theorem unique_topology (t : Tree) (ht : Valid t) (hfull : leaves t = 63) (hs : fitScore t = 40) :
    SameTopology t witness := by
  sorry

theorem strict_failure :
    (∀ t ∈ profile, Valid t ∧ leaves t = 63) ∧
    (∀ t ∈ profile, ¬ Displays t (0, 2, 1)) ∧
    StarDisplays profile (0, 2, 1) := by
  sorry

theorem contractions :
    contractionScore 15 = 40 ∧ ∀ k : Contraction, k ≠ 15 → contractionScore k ≤ 38 := by
  sorry

theorem replication (k : Nat) (t : Tree) :
    profileScore (repeatedProfile k) t = k * fitScore t := by
  sorry

theorem repeated_max (k : Nat) :
    profileScore (repeatedProfile k) witness = k * 40 ∧
    ∀ t, Valid t → leaves t = 63 → profileScore (repeatedProfile k) t ≤ k * 40 := by
  sorry

theorem repeated_failure (k : Nat) (hk : 0 < k) :
    StarDisplays (repeatedProfile k) (0, 2, 1) := by
  sorry

theorem robustness (k B : Nat) (hgap : B < k) (bonus : Tree → Nat)
    (hbonus : ∀ t, Valid t → leaves t = 63 → bonus t ≤ B)
    (t : Tree) (ht : Valid t) (hf : leaves t = 63)
    (hopt : profileScore (repeatedProfile k) witness + bonus witness ≤
      profileScore (repeatedProfile k) t + bonus t) :
    ∀ F ∈ forcedClades, HasClade t F := by
  sorry

theorem retained_maximum (t : Tree) (kept : Mask → Bool) (ht : Valid t) (hfull : leaves t = 63) :
    retainedScore t kept ≤ 40 := by
  sorry

theorem retained_attainment : retainedScore witness (fun _ => true) = 40 := by
  sorry

theorem retained_forced (t : Tree) (kept : Mask → Bool) (ht : Valid t)
    (hfull : leaves t = 63) (hs : retainedScore t kept = 40) :
    ∀ F ∈ forcedClades, HasClade t F ∧ kept F = true := by
  sorry

theorem retained_failure :
    (∀ t ∈ profile, Valid t ∧ leaves t = 63) ∧
    (∀ t ∈ profile, ¬ Displays t (0, 2, 1)) ∧ RetainedStarDisplays (0, 2, 1) := by
  sorry

theorem retained_replication (k : Nat) (t : Tree) (kept : Mask → Bool) :
    retainedProfileScore (repeatedProfile k) t kept = k * retainedScore t kept := by
  sorry

theorem retained_repeated_max (k : Nat) :
    retainedProfileScore (repeatedProfile k) witness (fun _ => true) = k * 40 ∧
    ∀ t kept, Valid t → leaves t = 63 →
      retainedProfileScore (repeatedProfile k) t kept ≤ k * 40 := by
  sorry

theorem retained_repeated_forced (k : Nat) (hk : 0 < k)
    (t : Tree) (kept : Mask → Bool) (ht : Valid t) (hf : leaves t = 63)
    (hs : retainedProfileScore (repeatedProfile k) t kept = k * 40) :
    ∀ F ∈ forcedClades, HasClade t F ∧ kept F = true := by
  sorry

theorem retained_robustness (k B : Nat) (hgap : B < k)
    (bonus : Tree → (Mask → Bool) → Nat)
    (hbonus : ∀ t kept, Valid t → leaves t = 63 → bonus t kept ≤ B)
    (t : Tree) (kept : Mask → Bool) (ht : Valid t) (hf : leaves t = 63)
    (hopt : retainedProfileScore (repeatedProfile k) witness (fun _ => true) +
        bonus witness (fun _ => true) ≤
      retainedProfileScore (repeatedProfile k) t kept + bonus t kept) :
    ∀ F ∈ forcedClades, HasClade t F ∧ kept F = true := by
  sorry

end TripletStarChallenge
