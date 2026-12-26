import TemporalCompletion.Main

namespace TemporalCompletionChallenge
open TemporalCompletion

theorem event_balance (xs : List Event) :
    retics xs + splits xs = xs.length := by
  exact TemporalCompletion.event_balance xs

theorem step_counts {xs ys : List Event} (h : Step xs ys) :
    ys.length = xs.length ∧ retics ys = retics xs + 1 ∧ splits xs = splits ys + 1 := by
  exact TemporalCompletion.step_counts h

theorem valid_step (w : ℕ) (xs : List Event) (hw : 2 ≤ w)
    (hv : valid w xs) (hp : 0 < splits xs) :
    ∃ ys, valid w ys ∧ Step xs ys := by
  exact TemporalCompletion.valid_step w xs hw hv hp

theorem chain_counts {w k : ℕ} {xs ys : List Event} (h : Chain w k xs ys) :
    valid w ys ∧ ys.length = xs.length ∧ retics ys = retics xs + k ∧
      splits xs = splits ys + k := by
  exact TemporalCompletion.chain_counts h

theorem realize (w : ℕ) (xs : List Event) (hw : 2 ≤ w)
    (hv : valid w xs) (k : ℕ) (hk : k ≤ splits xs) :
    ∃ ys, Chain w k xs ys := by
  exact TemporalCompletion.realize w xs hw hv k hk

theorem exact_augmentation (xs : List Event) (hv : valid 2 xs) (k : ℕ) :
    (∃ ys, Chain 2 k xs ys) ↔ k ≤ leaves xs - 2 - retics xs := by
  exact TemporalCompletion.exact_augmentation xs hv k

theorem global_upper (xs ys : List Event) (k : ℕ)
    (hl : leaves ys = leaves xs) (hr : retics ys = retics xs + k) :
    k ≤ leaves xs - 2 - retics xs := by
  exact TemporalCompletion.global_upper xs ys k hl hr

theorem saturated_completion (xs : List Event) (hv : valid 2 xs) :
    ∃ ys, Chain 2 (leaves xs - 2 - retics xs) xs ys ∧
      retics ys = leaves xs - 2 ∧ splits ys = 0 := by
  exact TemporalCompletion.saturated_completion xs hv
end TemporalCompletionChallenge
