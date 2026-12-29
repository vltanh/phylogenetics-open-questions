module

public import TripletPareto.Certificate

@[expose] public section
namespace TripletPareto

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- `lem:weights` The positive support rows are the multiplicities in the input profile. -/
theorem weights_correct :
    ((validTriples.map fun q => (q, support q)).filter
      (fun qw => decide (qw.2 ≠ 0))) = weights := by
  decide +kernel

private theorem drop_zero (xs : List (Triple × Nat)) (f : Triple → Nat) :
    (xs.map fun qw => qw.2 * f qw.1).sum =
    ((xs.filter (fun qw => decide (qw.2 ≠ 0))).map fun qw => qw.2 * f qw.1).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x.2 = 0 <;> simp [h, ih]

/-- `lem:compress` The weighted occurrence table computes the triplet-fit score. -/
theorem fitScore_eq_score (t : Tree) : fitScore t = score t := by
  unfold score
  rw [← weights_correct, ← drop_zero _ (fun q => if Displays t q then 1 else 0)]
  simp only [fitScore, List.map_map]
  rfl

theorem list_sum_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (by intro y hy; exact h y (by simp [hy])))

theorem sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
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

theorem score_le_rawScore (t : Tree) : score t ≤ rawScore t := by
  rw [← sum_raw]
  apply list_sum_le
  intro qw _
  apply Nat.mul_le_mul_left
  by_cases h : Displays t qw.1
  · simp only [ite_eq_left h]
    exact h
  · simp only [ite_eq_right h]
    exact Nat.zero_le _

/-- `lem:raw` Counting root hits bounds the fit score. -/
theorem fitScore_le_rawScore (t : Tree) : fitScore t ≤ rawScore t := by
  rw [fitScore_eq_score]
  exact score_le_rawScore t

/-- `lem:bound` The mask table bounds every valid rooted tree. -/
theorem rawScore_le_upper (t : Tree) (ht : Valid t) : rawScore t ≤ upper (leaves t) := by
  induction t with
  | empty => exact Nat.zero_le _
  | leaf a => exact Nat.zero_le _
  | fork l r il ir =>
    rcases ht with ⟨hl, hr, hd⟩
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (il hl) (ir hr)) _)
      (split_certificate _ _ hd)

theorem upper_full : upper 63 = 36 := by
  decide +kernel

/-- `thm:upper` Every full valid tree scores at most thirty-six. -/
theorem fitScore_le_36 (t : Tree) (ht : Valid t) (hfull : leaves t = 63) :
    fitScore t ≤ 36 := by
  have h := Nat.le_trans (fitScore_le_rawScore t) (rawScore_le_upper t ht)
  simpa [hfull, upper_full] using h

theorem inputs_valid :
    ∀ t ∈ profile, Valid t ∧ leaves t = 63 := by
  decide +kernel

theorem witness_valid : Valid witness ∧ leaves witness = 63 := by
  decide +kernel

/-- `lem:witness` The conflicting witness attains the upper bound. -/
theorem witness_score : fitScore witness = 36 := by
  rw [fitScore_eq_score]
  decide +kernel

theorem unanimous_triplet : ∀ t ∈ profile, Displays t (0, 1, 2) := by
  decide +kernel

theorem witness_conflict : ¬ Displays witness (0, 1, 2) ∧ Displays witness (0, 2, 1) := by
  decide +kernel

theorem unsupported_conflict : ∀ t ∈ profile, ¬ Displays t (0, 2, 1) := by
  decide +kernel

/-- `lem:ties` Each input attains the upper bound. -/
theorem input_scores : ∀ t ∈ profile, fitScore t = 36 := by
  have h : ∀ t ∈ profile, score t = 36 := by decide +kernel
  intro t ht
  rw [fitScore_eq_score]
  exact h t ht

/-- `lem:count` Each input displays twenty rooted triples. -/
theorem input_triple_counts :
    (profile.map fun t => (validTriples.filter fun q => decide (Displays t q)).length) =
      [20, 20, 20] := by
  decide +kernel

/-- `thm:ordinary` A maximizing tree contradicts a unanimous input triple. -/
theorem pareto_counterexample :
    (∀ t ∈ profile, Valid t ∧ leaves t = 63) ∧
    Valid witness ∧ leaves witness = 63 ∧
    (∀ t, Valid t → leaves t = 63 → fitScore t ≤ fitScore witness) ∧
    (∀ t ∈ profile, Displays t (0, 1, 2)) ∧
    (∀ t ∈ profile, ¬ Displays t (0, 2, 1)) ∧
    ¬ Displays witness (0, 1, 2) ∧ Displays witness (0, 2, 1) := by
  refine ⟨inputs_valid, witness_valid.1, witness_valid.2, ?_, unanimous_triplet,
    unsupported_conflict, witness_conflict.1, witness_conflict.2⟩
  intro t ht hf
  rw [witness_score]
  exact fitScore_le_36 t ht hf

end TripletPareto
