module

public import EditRadius.Starts

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem placed_lengths {W : Word} {r i : ℕ} {J : Finset Start} {ss : List Slot} {xs : List ℕ}
    (h : placed W r J i ss xs) : xs.length = ss.length ∧ i ≤ W.length := by
  induction ss generalizing i xs with
  | nil => cases xs <;> simp_all [placed]
  | cons s ss ih =>
    cases xs with
    | nil => simp [placed] at h
    | cons x xs =>
      rw [placed] at h
      obtain ⟨len, bound⟩ := ih h.2
      exact ⟨congrArg Nat.succ len, h.1.1.trans ((Nat.le_add_right ..).trans bound)⟩

theorem placed_earlier {W : Word} {r i j : ℕ} {J : Finset Start} {ss : List Slot} {xs : List ℕ}
    (h : placed W r J i ss xs) (le : j ≤ i) : placed W r J j ss xs := by
  cases ss <;> cases xs <;> simp only [placed] at h ⊢
  · exact le.trans h
  · exact ⟨⟨le.trans h.1.1, h.1.2⟩, h.2⟩

theorem placed_keys {W : Word} {r i : ℕ} {J : Finset Start} {ss : List Slot} {xs : List ℕ}
    (h : placed W r ∅ i ss xs) (agree : ∀ k x, k < ss.length → (k,x) ∈ J → (k,x) ∈ startKeys xs) :
    placed W r J i ss xs := by
  induction ss generalizing i xs with
  | nil => cases xs <;> exact h
  | cons s ss ih =>
    cases xs with
    | nil => exact h
    | cons x xs =>
      rw [placed] at h ⊢
      have len := (placed_lengths h.2).1
      refine ⟨⟨h.1.1, h.1.2.1, ?_⟩, ih h.2 ?_⟩
      · intro y hy
        have mem := agree ss.length y (Nat.lt_succ_self _) hy
        rw [startKeys, mem_insert] at mem
        rcases mem with eq | mem
        · exact (congrArg Prod.snd eq).symm
        · have := key_tag mem
          omega
      · intro k y hk hy
        have mem := agree k y (Nat.lt_succ_of_lt hk) hy
        rw [startKeys, mem_insert] at mem
        exact mem.resolve_left (fun eq => hk.ne ((congrArg Prod.fst eq).trans len))

/-- **Lemma 24** (`lem:templates`). The greedy placement meets all conditions whenever it returns starts. -/
theorem greedy_sound {W : Word} {r i : ℕ} {J : Finset Start} {ss : List Slot} {xs : List ℕ}
    (h : greedy W r J i ss = some xs) : placed W r J i ss xs := by
  induction ss generalizing i xs with
  | nil =>
    rw [greedy] at h
    split at h
    · rename_i hi
      cases h
      exact hi
    · contradiction
  | cons s ss ih =>
    rw [greedy] at h
    split at h
    · rename_i ex
      obtain ⟨ys, tail, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [placed]
      exact ⟨Nat.sInf_mem (s := {x | allowedStart W r J i ss.length s x}) ex, ih tail⟩
    · contradiction

/-- **Lemma 24** (`lem:templates`). A feasible placement guarantees success of the greedy rule. -/
theorem greedy_complete {W : Word} {r i : ℕ} {J : Finset Start} {ss : List Slot} {xs : List ℕ}
    (h : placed W r J i ss xs) : ∃ ys, greedy W r J i ss = some ys := by
  induction ss generalizing i xs with
  | nil =>
    cases xs with
    | nil => exact ⟨[], by rw [greedy, ite_eq_left (show i ≤ W.length from h)]⟩
    | cons => simp [placed] at h
  | cons s ss ih =>
    cases xs with
    | nil => simp [placed] at h
    | cons x xs =>
      rw [placed] at h
      have ex : ∃ y, allowedStart W r J i ss.length s y := ⟨x, h.1⟩
      let y := sInf {y | allowedStart W r J i ss.length s y}
      have le : y ≤ x := Nat.sInf_le (s := {y | allowedStart W r J i ss.length s y}) h.1
      obtain ⟨ys, tail⟩ := ih (placed_earlier h.2 (Nat.add_le_add_right le _))
      refine ⟨y::ys, ?_⟩
      rw [greedy, ite_eq_left ex]
      exact Option.map_eq_some_iff.mpr ⟨ys, tail, rfl⟩

end EditRadius
