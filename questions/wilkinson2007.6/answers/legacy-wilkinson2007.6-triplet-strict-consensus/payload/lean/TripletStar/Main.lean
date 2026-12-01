module

public import TripletStar.Certificate

@[expose] public section
namespace TripletStar

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem weights_correct :
    ((validTriples.map fun q => (q, support q)).filter
      (fun qw => decide (qw.2 ≠ 0))) = weights := by decide +kernel

private theorem drop_zero (xs : List (Triple × Nat)) (f : Triple → Nat) :
    (xs.map fun qw => qw.2 * f qw.1).sum =
    ((xs.filter (fun qw => decide (qw.2 ≠ 0))).map fun qw => qw.2 * f qw.1).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x.2 = 0 <;> simp [h, ih]

/-- The explicit weighted score is exactly the four-tree triplet-fit score. -/
theorem fitScore_eq_score (t : Tree) : fitScore t = score t := by
  unfold score
  rw [← weights_correct, ← drop_zero _ (fun q => if Displays t q then 1 else 0)]
  simp only [fitScore, profileScore, support, List.map_map] <;> rfl

private theorem list_sum_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (by intro y hy; exact h y (by simp [hy])))

private theorem sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_raw (t : Tree) :
    (weights.map fun qw => qw.2 * hits t qw.1).sum = rawScore t := by
  induction t with
  | empty => simp [hits, rawScore, weights]
  | leaf a => simp [hits, rawScore, weights]
  | fork l r il ir =>
    simp only [hits, Nat.mul_add, sum_map_add, il, ir, rawScore, crossScore]

/-- Counting display nodes can only increase a triplet-fit score. -/
theorem score_le_rawScore (t : Tree) : score t ≤ rawScore t := by
  rw [← sum_raw]
  apply list_sum_le
  intro qw _
  apply Nat.mul_le_mul_left
  by_cases h : Displays t qw.1
  · simp only [if_pos h]
    exact h
  · simp only [if_neg h]
    exact Nat.zero_le _

theorem fitScore_le_rawScore (t : Tree) : fitScore t ≤ rawScore t := by
  rw [fitScore_eq_score]
  exact score_le_rawScore t

/-- The certificate bounds every valid rooted tree, including partial trees. -/
theorem rawScore_le_upper (t : Tree) (ht : Valid t) : rawScore t ≤ upper (leaves t) := by
  induction t with
  | empty => exact Nat.zero_le _
  | leaf a => exact Nat.zero_le _
  | fork l r il ir =>
    rcases ht with ⟨hl, hr, hd⟩
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (il hl) (ir hr)) _)
      (split_certificate _ _ hd)

theorem fitScore_le_40 (t : Tree) (ht : Valid t) (hfull : leaves t = 63) : fitScore t ≤ 40 := by
  rw [fitScore_eq_score]
  have h := Nat.le_trans (score_le_rawScore t) (rawScore_le_upper t ht)
  simpa [hfull, upper_full] using h

theorem own_clade (t : Tree) : HasClade t (leaves t) := by
  cases t <;> simp [HasClade]

/-- The second certificate bounds every tree omitting a designated clade. -/
theorem rawScore_le_avoiding (F : Mask) (hf : F ∈ forcedClades)
    (t : Tree) (ht : Valid t) (hn : ¬ HasClade t F) :
    rawScore t ≤ avoidingUpper F (leaves t) := by
  induction t with
  | empty => exact Nat.zero_le _
  | leaf a => exact Nat.zero_le _
  | fork l r il ir =>
    rcases ht with ⟨hl, hr, hd⟩
    have hnl : ¬ HasClade l F := fun h => hn (Or.inr (Or.inl h))
    have hnr : ¬ HasClade r F := fun h => hn (Or.inr (Or.inr h))
    have hla : leaves l ≠ F := by
      intro h
      apply hnl
      rw [← h]
      exact own_clade l
    have hra : leaves r ≠ F := by
      intro h
      apply hnr
      rw [← h]
      exact own_clade r
    have hroot : union (leaves l) (leaves r) ≠ F := by
      intro h
      exact hn (Or.inl h.symm)
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (il hl hnl) (ir hr hnr)) _)
      (avoiding_certificate F _ _ hf hd hla hra hroot)

theorem avoiding_score_le_39 (F : Mask) (hf : F ∈ forcedClades)
    (t : Tree) (ht : Valid t) (hfull : leaves t = 63) (hn : ¬ HasClade t F) :
    fitScore t ≤ 39 := by
  have h := Nat.le_trans (fitScore_le_rawScore t) (rawScore_le_avoiding F hf t ht hn)
  rw [hfull] at h
  exact Nat.le_trans h (avoiding_full F hf)

theorem optimizer_forced_clades (t : Tree) (ht : Valid t)
    (hfull : leaves t = 63) (hs : fitScore t = 40) :
    ∀ F ∈ forcedClades, HasClade t F := by
  intro F hf
  by_cases h : HasClade t F
  · exact h
  · have hu := avoiding_score_le_39 F hf t ht hfull h
    omega

theorem inputs_valid : ∀ t ∈ profile, Valid t ∧ leaves t = 63 := by decide +kernel

theorem witness_valid : Valid witness ∧ leaves witness = 63 := by decide +kernel

theorem witness_score : fitScore witness = 40 := by
  rw [fitScore_eq_score] <;> decide +kernel

theorem unsupported_triplet : ∀ t ∈ profile, ¬ Displays t (0, 2, 1) := by decide +kernel

theorem witness_displays_unsupported : Displays witness (0, 2, 1) := by decide +kernel

theorem input_triple_counts :
    (profile.map fun t => (validTriples.filter fun q => decide (Displays t q)).length) =
      [20, 20, 20, 20] := by decide +kernel

theorem input_scores : (profile.map fitScore) = [39, 32, 34, 39] := by
  rw [show fitScore = score from funext fitScore_eq_score]
  decide +kernel

theorem common_optimal_clade : CommonOptimalClade profile 61 := by
  intro t ht hfull hopt
  have hlow := hopt witness witness_valid.1 witness_valid.2
  change fitScore witness ≤ fitScore t at hlow
  rw [witness_score] at hlow
  have hu := fitScore_le_40 t ht hfull
  have he : fitScore t = 40 := by omega
  exact optimizer_forced_clades t ht hfull he 61 (by decide)

/-- The strict consensus itself retains a triple contradicted by every input. -/
theorem strict_consensus_counterexample :
    (∀ t ∈ profile, Valid t ∧ leaves t = 63) ∧
    (∀ t ∈ profile, ¬ Displays t (0, 2, 1)) ∧
    StarDisplays profile (0, 2, 1) := by
  exact ⟨inputs_valid, unsupported_triplet, 61, common_optimal_clade, by decide⟩

end TripletStar
