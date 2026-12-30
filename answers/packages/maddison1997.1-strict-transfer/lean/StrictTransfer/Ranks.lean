module

public import StrictTransfer.Time
public import StrictTransfer.RankDefs

@[expose] public section

namespace StrictTransfer.Proof
open Finset

variable {V : Type*} [PartialOrder V] {k : ℕ} (w : Word V k)

theorem from_times {birth : V → ℕ} {date : Fin k → ℕ} (h : Timed w birth date) :
    Ordered w := by
  intro i j hij x y hx hy hyx
  have a := (h.2.2 i x hx).1
  have b := (h.2.2 j y hy).2 x hyx
  exact (not_lt_of_ge ((a.le).trans (h.2.1.monotone hij))) b

theorem to_times {gap : V → ℕ} (h : Calendar w gap)
    {H : ℕ} (hh : 0 < H) (rank : V → ℕ)
    (hr : StrictMono rank) (hb : ∀ x, 0 < rank x ∧ rank x < H) :
    Timed w (liftGap H rank gap) (tick H) := by
  refine ⟨?_,?_,?_⟩
  · intro x y hxy
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left H (h.2.1 hxy.le)) (hr hxy)
  · intro i j hij
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hij hh) _
  · intro i x hx
    have a := h.2.2 i x hx
    refine ⟨Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left H a.1) (hb x).2,?_⟩
    intro y hxy
    have b := Nat.mul_le_mul_left H (show i.val+1 ≤ gap y from a.2 y hxy)
    rw [Nat.mul_succ] at b
    exact lt_of_le_of_lt b (Nat.lt_add_of_pos_right (hb y).1)

omit [PartialOrder V] in
theorem lift_injective {H : ℕ} (rank gap : V → ℕ) (hr : Function.Injective rank)
    (hb : ∀ x, rank x < H) : Function.Injective (liftGap H rank gap) := by
  intro x y he
  unfold liftGap at he
  apply hr
  have hv (u : V) : (H * gap u + rank u) % H = rank u := by
    rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (hb u)]
  exact (hv x).symm.trans ((congrArg (· % H) he).trans (hv y))

variable [DecidableLT V]

theorem timed_iff {H : ℕ} (hh : 0 < H) (rank : V → ℕ) (hr : StrictMono rank)
    (hb : ∀ x, 0 < rank x ∧ rank x < H) :
    Ordered w ↔ ∃ birth date, Timed w birth date := by
  exact ⟨fun h => ⟨_,_,to_times w (earliest w h) hh rank hr hb⟩,
    fun ⟨_,_,h⟩ => from_times w h⟩

end StrictTransfer.Proof
