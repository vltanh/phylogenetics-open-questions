import TemporalCompletion.Defs

namespace TemporalCompletion

theorem event_balance (xs : List Event) :
    retics xs + splits xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp [retics, splits] <;> omega

theorem step_counts {xs ys : List Event} (h : Step xs ys) :
    ys.length = xs.length ∧ retics ys = retics xs + 1 ∧ splits xs = splits ys + 1 := by
  induction h with
  | here i j es => simp [retics, splits]
  | later e h ih =>
    rcases ih with ⟨hl, hr, hs⟩
    cases e <;> simp [retics, splits] <;> omega

theorem valid_step (w : ℕ) (xs : List Event) (hw : 2 ≤ w)
    (hv : valid w xs) (hp : 0 < splits xs) :
    ∃ ys, valid w ys ∧ Step xs ys := by
  induction xs generalizing w with
  | nil => simp [splits] at hp
  | cons e es ih =>
    have hparts : e.Valid w ∧ valid (w + 1) es := hv
    rcases hparts with ⟨he, ht⟩
    cases e with
    | split i =>
      have hi : i < w := he
      let j : ℕ := if i = 0 then 1 else 0
      have hj : j < w := by
        dsimp [j]
        split <;> omega
      have hne : i ≠ j := by
        dsimp [j]
        split <;> omega
      exact ⟨.hybrid i j :: es, ⟨⟨hi, hj, hne⟩, ht⟩, Step.here i j es⟩
    | hybrid i j =>
      have hp' : 0 < splits es := by simpa [splits] using hp
      obtain ⟨ys, hy, hs⟩ := ih (w := w + 1) (by omega) ht hp'
      exact ⟨.hybrid i j :: ys, ⟨he, hy⟩, Step.later (.hybrid i j) hs⟩

theorem chain_counts {w k : ℕ} {xs ys : List Event} (h : Chain w k xs ys) :
    valid w ys ∧ ys.length = xs.length ∧ retics ys = retics xs + k ∧
      splits xs = splits ys + k := by
  induction h with
  | zero hv => exact ⟨hv, rfl, by omega, by omega⟩
  | succ hv hs ht ih =>
    rcases step_counts hs with ⟨hl, hr, hsp⟩
    rcases ih with ⟨hz, hl', hr', hsp'⟩
    exact ⟨hz, by omega, by omega, by omega⟩

theorem realize (w : ℕ) (xs : List Event) (hw : 2 ≤ w)
    (hv : valid w xs) (k : ℕ) (hk : k ≤ splits xs) :
    ∃ ys, Chain w k xs ys := by
  induction k generalizing xs with
  | zero => exact ⟨xs, Chain.zero hv⟩
  | succ k ih =>
    obtain ⟨ys, hy, hs⟩ := valid_step w xs hw hv (by omega)
    have hsp := (step_counts hs).2.2
    obtain ⟨zs, hz⟩ := ih (xs := ys) hy (by omega)
    exact ⟨zs, Chain.succ hv hs hz⟩

theorem exact_augmentation (xs : List Event) (hv : valid 2 xs) (k : ℕ) :
    (∃ ys, Chain 2 k xs ys) ↔ k ≤ leaves xs - 2 - retics xs := by
  have hb := event_balance xs
  constructor
  · rintro ⟨ys, h⟩
    have hc := (chain_counts h).2.2.2
    unfold leaves
    omega
  · intro hk
    unfold leaves at hk
    exact realize 2 xs (by omega) hv k (by omega)

theorem global_upper (xs ys : List Event) (k : ℕ)
    (hl : leaves ys = leaves xs) (hr : retics ys = retics xs + k) :
    k ≤ leaves xs - 2 - retics xs := by
  have hx := event_balance xs
  have hy := event_balance ys
  unfold leaves at hl ⊢
  omega

theorem saturated_completion (xs : List Event) (hv : valid 2 xs) :
    ∃ ys, Chain 2 (leaves xs - 2 - retics xs) xs ys ∧
      retics ys = leaves xs - 2 ∧ splits ys = 0 := by
  have hb := event_balance xs
  have hex := (exact_augmentation xs hv (leaves xs - 2 - retics xs)).mpr (Nat.le_refl _)
  obtain ⟨ys, h⟩ := hex
  rcases chain_counts h with ⟨hv', hl, hr, hs⟩
  refine ⟨ys, h, ?_, ?_⟩ <;> unfold leaves at * <;> omega
end TemporalCompletion
