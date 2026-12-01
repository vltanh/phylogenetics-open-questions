module

public import TripletStar.Topology

@[expose] public section
namespace TripletStar

private theorem map_sum_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem support_append (P Q : List Tree) (q : Triple) :
    supportFor (P ++ Q) q = supportFor P q + supportFor Q q := by
  simp [supportFor, List.map_append, List.sum_append]

theorem profileScore_append (P Q : List Tree) (t : Tree) :
    profileScore (P ++ Q) t = profileScore P t + profileScore Q t := by
  simp only [profileScore, support_append, Nat.add_mul, map_sum_add]

theorem repeatedProfile_succ (k : Nat) :
    repeatedProfile (k + 1) = profile ++ repeatedProfile k := by
  simp [repeatedProfile, List.replicate_succ]

/-- Replication is performed on the input profile, not only on an abstract score. -/
theorem repeated_score (k : Nat) (t : Tree) :
    profileScore (repeatedProfile k) t = k * fitScore t := by
  induction k with
  | zero => simp [repeatedProfile, profileScore, supportFor, List.map_const', List.sum_replicate_nat]
  | succ k ih =>
    rw [repeatedProfile_succ, profileScore_append, ih, Nat.add_mul, Nat.one_mul]
    change fitScore t + k * fitScore t = k * fitScore t + fitScore t
    omega

theorem repeated_maximum (k : Nat) :
    profileScore (repeatedProfile k) witness = k * 40 ∧
    ∀ t, Valid t → leaves t = 63 → profileScore (repeatedProfile k) t ≤ k * 40 := by
  constructor
  · rw [repeated_score, witness_score]
  · intro t ht hf
    rw [repeated_score]
    exact Nat.mul_le_mul_left k (fitScore_le_40 t ht hf)

theorem repeated_forced_clade (k : Nat) (hk : 0 < k) :
    CommonOptimalClade (repeatedProfile k) 61 := by
  intro t ht hf hopt
  have hlow := hopt witness witness_valid.1 witness_valid.2
  rw [repeated_score, repeated_score, witness_score] at hlow
  have hu := fitScore_le_40 t ht hf
  have he : fitScore t = 40 := by
    by_cases h : fitScore t = 40
    · exact h
    · have hsmall : fitScore t ≤ 39 := by omega
      have hs := Nat.mul_le_mul_left k hsmall
      omega
  exact optimizer_forced_clades t ht hf he 61 (by decide)

theorem repeated_strict_failure (k : Nat) (hk : 0 < k) :
    StarDisplays (repeatedProfile k) (0, 2, 1) := by
  exact ⟨61, repeated_forced_clade k hk, by decide⟩

/-- A bounded nonnegative score perturbation cannot remove a forced clade when its
    entire range is smaller than the replicated one-unit gap. -/
theorem perturbation_robustness (k B : Nat) (hgap : B < k) (bonus : Tree → Nat)
    (hbonus : ∀ t, Valid t → leaves t = 63 → bonus t ≤ B)
    (t : Tree) (ht : Valid t) (hf : leaves t = 63)
    (hopt : profileScore (repeatedProfile k) witness + bonus witness ≤
      profileScore (repeatedProfile k) t + bonus t) :
    ∀ F ∈ forcedClades, HasClade t F := by
  intro F hF
  by_cases h : HasClade t F
  · exact h
  · have hsmall := avoiding_score_le_39 F hF t ht hf h
    have hs := Nat.mul_le_mul_left k hsmall
    have hb := hbonus t ht hf
    rw [repeated_score, repeated_score, witness_score] at hopt
    omega

end TripletStar
