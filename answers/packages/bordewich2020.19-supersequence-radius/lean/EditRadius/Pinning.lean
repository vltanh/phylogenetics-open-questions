module

public import EditRadius.Visibility
public import EditRadius.Paint

@[expose] public noncomputable section

namespace EditRadius

open Finset

private theorem capped_distinct {r x y : ℕ} (h : cap r x = cap r y) (ne : x ≠ y) :
    radix r-1 ≤ x ∧ radix r-1 ≤ y := by
  have eq : min x (radix r-1) = min y (radix r-1) := congrArg Fin.val h
  omega

private theorem near_bound (W : Word) (r : ℕ) (e : Event) : nearLetter r W e ≤ 2*D r+1 := by
  unfold nearLetter
  generalize hh : List.find? _ _ = o
  cases o with
  | none => exact le_rfl
  | some d => exact (List.mem_range.mp (List.mem_of_find?_eq_some hh)).le

theorem mark_flags {W : Word} {r : ℕ} {d : Duo} (h : sameMark W r d) :
    d.1.read = d.2.read ∧ d.1.emit.isSome = d.2.emit.isSome ∧
      nearLetter r W d.1 = nearLetter r W d.2 := by
  obtain ⟨_, _, eq⟩ := h
  refine ⟨congrArg Prod.fst eq, congrArg (fun x => x.2.1) eq, ?_⟩
  have offset : cap r (nearLetter r W d.1) = cap r (nearLetter r W d.2) :=
    congrArg (fun x : Shape r => x.2.2 4) eq
  by_contra ne
  have large := (capped_distinct offset ne).1
  have := near_bound W r d.1
  unfold radix at large
  omega

theorem pin_position {W : Word} {r : ℕ} {d : Duo} (h : sameMark W r d)
    (same : tile W r d.1 = tile W r d.2)
    (h1 : d.1.pos ≤ W.length) (h2 : d.2.pos ≤ W.length) (ne : d.1.pos ≠ d.2.pos) :
    let k := tile W r d.1
    let a := edge W r k
    let b := edge W r (k+1)
    let p := cycleLen W r k
    a+3*H r < d.1.pos ∧ d.1.pos+3*H r < b ∧
    a+3*H r < d.2.pos ∧ d.2.pos+3*H r < b ∧ p ∈ shortPeriods W r a b ∧
      (d.1.pos-a)%p = (d.2.pos-a)%p := by
  intro k a b p
  obtain ⟨_, _, eq⟩ := h
  have hk : tile W r d.2 = k := same.symm
  have fields := congrArg (fun x : Shape r => x.2.2) eq
  have left : cap r (d.1.pos-a) = cap r (d.2.pos-edge W r (tile W r d.2)) := congrFun fields 0
  have right : cap r (b-d.1.pos) = cap r (edge W r (tile W r d.2+1)-d.2.pos) := congrFun fields 1
  have phases : cap r ((d.1.pos-a)%p) =
      cap r ((d.2.pos-edge W r (tile W r d.2))%cycleLen W r (tile W r d.2)) := congrFun fields 3
  rw [hk] at left right phases
  have lo1 : a ≤ d.1.pos := seg_first W r _
  have hi1 : d.1.pos ≤ b := seg_last h1
  have lo2 : a ≤ d.2.pos := by unfold a; rw [← hk]; exact seg_first W r _
  have hi2 : d.2.pos ≤ b := by unfold b; rw [← hk]; exact seg_last h2
  have lows := capped_distinct left (by omega)
  have highs := capped_distinct right (by omega)
  unfold radix at lows highs
  have long : a+B r < b := by
    have := big_margin r
    unfold B
    omega
  have per : p ∈ shortPeriods W r a b := cycle_spec long
  refine ⟨by omega, by omega, by omega, by omega, per, ?_⟩
  by_contra diff
  have large := (capped_distinct phases diff).1
  have := Nat.mod_lt (d.1.pos-a) per.1
  have := per.2.1
  unfold radix at large
  omega

theorem color_of_pair {W : Word} {r : ℕ} {z : List Event} {d : Duo}
    (vis : Visible W r z d) (h : sameMark W r d)
    (same : tile W r d.1 = tile W r d.2)
    (h1 : d.1.pos ≤ W.length) (h2 : d.2.pos ≤ W.length) : colorOK W r z d.1 d.2 := by
  obtain ⟨_, emit, offset⟩ := mark_flags h
  refine ⟨emit, vis.symbol, offset, ?_⟩
  by_cases equal : d.1.pos = d.2.pos
  · rw [equal]
    exact fun _ _ hd => ⟨hd, rfl⟩
  obtain ⟨lo1, hi1, lo2, hi2, per, phase⟩ := pin_position h same h1 h2 equal
  exact period_windows per (edge_le ..) lo1 hi1 lo2 hi2 phase

end EditRadius
