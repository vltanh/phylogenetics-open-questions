module

public import AugistLikelihood.HistoryDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace AugistLikelihood

/-- `lem:factor` Separation of the event count from conditional path weights. -/
theorem branchConfigurationMass {Path : Type*} [Fintype Path]
    (countProbability : ℝ) (pathGivenCount : Path → ℝ) (reaches : Path → Prop) [DecidablePred reaches] :
    (∑ p, if reaches p then countProbability * pathGivenCount p else 0) =
      countProbability * (∑ p, if reaches p then pathGivenCount p else 0) := by
  rw [mul_sum]
  exact sum_congr rfl fun p _ => by split <;> simp

variable {N : Type*} [DecidableEq N]

/-- `lem:merge` A surviving pair choice reduces the configuration size by one. -/
theorem mergeCard (parent : Parent N) (a p b : Finset N)
    (hp : p ∈ a.powersetCard 2) (hm : merge parent a p = some b) :
    b.card + 1 = a.card := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hp
  unfold merge at hm
  split at hm
  next r _ =>
    split at hm
    · contradiction
    next hr =>
      have hx : r ∉ a \ p := fun h => hr (mem_sdiff.mp h).1
      replace hm := Option.some.inj hm
      rw [← hm, card_insert_of_notMem hx, ← card_sdiff_add_card_eq_card hs, hc]
  · contradiction

/-- `lem:layers` Surviving histories occupy the count layer prescribed by the number of events. -/
theorem pathCard (parent : Parent N) (n : ℕ) (a b : Finset N)
    (h : history parent n a b ≠ 0) :
    b.card + n = a.card := by
  induction n generalizing a with
  | zero =>
    unfold history at h
    simp [pathValue, atom] at h
    simp [h]
  | succ n ih =>
    by_contra hne
    apply h
    rw [history, pathValue]
    refine div_eq_zero_iff.mpr (.inl (sum_eq_zero fun p hp => ?_))
    cases hm : merge parent a p with
    | none => rfl
    | some c =>
      by_contra hc
      have he := ih c hc
      have hm' := mergeCard parent a p c hp hm
      omega

/-- `lem:pathrange` Uniform transfer over all pairs preserves the unit interval for payoffs. -/
theorem pathRange (parent : Parent N) (n : ℕ) (a : Finset N)
    (f : Finset N → ℝ) (hf : ∀ b, f b ∈ Set.Icc (0:ℝ) 1) :
    pathValue parent n a f ∈ Set.Icc (0:ℝ) 1 := by
  induction n generalizing a with
  | zero => exact hf a
  | succ n ih =>
    rw [pathValue]
    let z := fun p => outcome (fun b => pathValue parent n b f) (merge parent a p)
    have hz : ∀ p, z p ∈ Set.Icc (0:ℝ) 1 := by
      intro p
      unfold z
      cases merge parent a p with
      | some b => exact ih b
      | none => exact ⟨le_rfl,zero_le_one⟩
    refine ⟨div_nonneg (sum_nonneg fun p _ => (hz p).1) (Nat.cast_nonneg _), ?_⟩
    have hu : (∑ p ∈ a.powersetCard 2, z p) ≤ (pairs a.card:ℝ) :=
      calc
        _ ≤ ∑ _ ∈ a.powersetCard 2, (1:ℝ) := sum_le_sum fun p _ => (hz p).2
        _ = _ := by simp [card_powersetCard, pairs]
    by_cases h : pairs a.card = 0
    · simp [h]
    exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).mpr hu

variable [Fintype N]

/-- `lem:expansion` The path expectation is the integral against the compatible history masses. -/
theorem pathExpansion (parent : Parent N) (n : ℕ) (a : Finset N)
    (f : Finset N → ℝ) :
    pathValue parent n a f = ∑ b, history parent n a b * f b := by
  induction n generalizing a with
  | zero => simp [history, pathValue, atom]
  | succ n ih =>
    simp only [history, pathValue, div_mul_eq_mul_div, ← sum_div, sum_mul]
    rw [sum_comm (s := univ)]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    cases merge parent a p with
    | some b => exact ih b
    | none => simp [outcome]

omit [Fintype N] in
private lemma path_append (parent : Parent N) (n m : ℕ) (a : Finset N)
    (f : Finset N → ℝ) :
    pathValue parent (n+m) a f =
    pathValue parent n a (fun b => pathValue parent m b f) := by
  induction n generalizing a with
  | zero => simp [pathValue]
  | succ n ih =>
    rw [Nat.succ_add, pathValue, pathValue]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    cases merge parent a p with
    | some b => exact ih b
    | none => rfl

/-- `thm:history` Forward transfer sums all compatible histories exactly. -/
theorem forwardHistory (parent : Parent N) (n : ℕ) (a b : Finset N) :
    history parent (n+1) a b =
    ∑ c, history parent n a c * history parent 1 c b := by
  rw [history, path_append, pathExpansion]
  rfl

end AugistLikelihood
