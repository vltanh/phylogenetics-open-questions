module

public import EditRadius.Run
public import EditRadius.Repeat
public import EditRadius.Cuts

@[expose] public noncomputable section

namespace EditRadius

open Finset

private theorem intervals_fit (r : ℕ) : 3*D r*(r+1) ≤ H r := by
  have hr : r+1 ≤ D r := by unfold D; omega
  calc
    _ ≤ 3*D r*D r := Nat.mul_le_mul_left _ hr
    _ = 3*(D r)^2 := by ring
    _ ≤ H r := Nat.mul_le_mul_right _ (by decide : 3 ≤ 100)

/-- Lemma `lem:phase`. The periodic extensions agree for a full period starting
at the first source boundary in the matching test interval. -/
theorem Track.phase_cut {W X T : Word} {r n i j x y a b l p : ℕ}
    (t : Track X T n) (hn : n ≤ r)
    (sx : Stretch W X l (l+H r) x) (st : Stretch W T i j y)
    (dx : l ≤ x+r ∧ x ≤ l+r) (dy : i ≤ y+2*r ∧ y ≤ i+2*r)
    (ha : a ≤ i) (hb : j ≤ b) (hw : b ≤ W.length)
    (lo : i+D r ≤ l) (hi : l+H r+D r ≤ j)
    (hp : p ∈ shortPeriods W r a b) (hm : p = sInf (shortPeriods W r a b)) :
    ∃ u v, l ≤ u ∧ u ≤ l+H r ∧ i ≤ v ∧ v ≤ j ∧ u < v+D r ∧ v < u+D r ∧
      (u-a)%p = 0 ∧ (v-a)%p = 0 ∧ t.f (x+(u-l)) = y+(v-i) := by
  let e := fun k => l + 3*D r*k
  have mono : Monotone e := fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
  have start : e 0 = l := by simp [e]
  have stop : e (r+1) ≤ l+H r := Nat.add_le_add_left (intervals_fit r) _
  obtain ⟨k, hk, c, hc, hcj, left, right, letters, cuts⟩ :=
    t.match_run hn sx st (hb.trans hw) dx dy e mono start.ge stop
      (lo.trans start.ge) ((Nat.add_le_add_right stop _).trans hi)
  have width : e (k+1) = e k + 3*D r := by unfold e; rw [Nat.mul_succ, Nat.add_assoc]
  have low : l ≤ e k := start.ge.trans (mono (Nat.zero_le _))
  have high : e (k+1) ≤ l+H r := (mono hk).trans stop
  rw [width, Nat.add_sub_cancel_left] at hcj letters cuts
  rw [width] at high
  have cyc := period_primitive hp hm
  obtain ⟨pos, bound, per⟩ := hp
  have run (d : ℕ) (hd : d < 2*p) :
      rotating W a p (e k-a+d) = rotating W a p (c-a+d) := by
    have eq := letters d (by omega)
    rw [period_read (i:=e k+d) pos per (by omega) (by omega),
      period_read (i:=c+d) pos per (by omega) (by omega),
      show e k+d-a = e k-a+d by omega, show c+d-a = c-a+d by omega] at eq
    exact eq
  obtain ⟨d, hd, hu, hv⟩ := period_cut _ (e k-a) (c-a) p cyc run
  refine ⟨e k+d, c+d, by omega, by omega, by omega, by omega, by omega, by omega,
    ?_, ?_, cuts d (by omega)⟩
  · rwa [show e k+d-a = e k-a+d by omega]
  · rwa [show c+d-a = c-a+d by omega]

end EditRadius
