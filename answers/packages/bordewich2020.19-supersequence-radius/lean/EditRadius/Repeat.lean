module

public import EditRadius.Segments
public import EditRadius.Copies

@[expose] public noncomputable section

namespace EditRadius

open Finset

def rotating (W : Word) (a p i : ℕ) := glyph W (a + i%p)

/-- In `lem:repetition`, reducing the offset modulo the period preserves the letter. -/
theorem period_read {W : Word} {a b p i : ℕ} (hp : 0 < p)
    (per : windowPeriod (glyph W) a (b-a) p) (hi : a ≤ i) (hj : i < b) :
    glyph W i = rotating W a p (i-a) := by
  have read (j : ℕ) (bound : j < b-a) : glyph W (a+j) = rotating W a p j := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases lt_or_ge j p with small | large
      · rw [rotating, Nat.mod_eq_of_lt small]
      have step := per (j-p) (by omega)
      rw [Nat.sub_add_cancel large] at step
      rw [← step, ih (j-p) (by omega) (by omega)]
      unfold rotating
      rw [Nat.mod_eq_sub_mod large]
  simpa only [Nat.add_sub_of_le hi] using read (i-a) (by omega)

/-- A nonzero shift modulo `p` preserving the extension would shorten the window's period. -/
theorem period_primitive {W : Word} {r a b p : ℕ}
    (hp : p ∈ shortPeriods W r a b) (hm : p = sInf (shortPeriods W r a b)) :
    primitivePeriod (rotating W a p) p := by
  obtain ⟨pos, bound, per⟩ := hp
  have reduce (j : ℕ) : rotating W a p j = rotating W a p (j%p) := by simp [rotating]
  refine ⟨pos, reduce, ?_⟩
  intro d hd hdp
  by_contra! fixed
  have shift (j : ℕ) : rotating W a p j = rotating W a p (d+j) := by
    rw [reduce j, fixed _ (Nat.mod_lt j pos)]
    unfold rotating
    rw [Nat.add_mod_mod]
  have shorter : d ∈ shortPeriods W r a b := by
    refine ⟨hd, hdp.le.trans bound, ?_⟩
    intro j hj
    rw [period_read (i:=a+j) pos per (by omega) (by omega),
      period_read (i:=a+(j+d)) pos per (by omega) (by omega),
      Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.add_comm j d]
    exact shift j
  exact hdp.not_ge (hm.trans_le (Nat.sInf_le shorter))

theorem period_letter {W : Word} {a b p i j : ℕ} (hp : 0 < p)
    (per : windowPeriod (glyph W) a (b-a) p) (hb : b ≤ W.length)
    (hi : a ≤ i) (hii : i < b) (hj : a ≤ j) (hjj : j < b)
    (same : (i-a)%p = (j-a)%p) : W[i]? = W[j]? := by
  have read (k : ℕ) (hk : k < b) : W[k]? = some (glyph W k) := by
    simp [glyph, List.getElem?_eq_getElem (hk.trans_le hb)]
  rw [read i hii, read j hjj, period_read hp per hi hii, period_read hp per hj hjj]
  unfold rotating
  rw [same]

theorem period_slice {W : Word} {a b p i j l : ℕ} (hp : 0 < p)
    (per : windowPeriod (glyph W) a (b-a) p) (hb : b ≤ W.length)
    (hi : a ≤ i) (hii : i+l ≤ b) (hj : a ≤ j) (hjj : j+l ≤ b)
    (same : (i-a)%p = (j-a)%p) : sl W i (i+l) = sl W j (j+l) := by
  refine sl_eq (hii.trans hb) (hjj.trans hb) (by omega) ?_
  intro k hk
  apply period_letter hp per hb (by omega) (by omega) (by omega) (by omega)
  rw [show i+k-a = i-a+k by omega, show j+k-a = j-a+k by omega,
    ← Nat.mod_add_mod, same, Nat.mod_add_mod]

/-- A slice starting at phase zero and ending after whole periods repeats the first period. -/
theorem period_copies {W : Word} {a b p i n : ℕ} (hp : 0 < p)
    (per : windowPeriod (glyph W) a (b-a) p) (hb : b ≤ W.length)
    (hi : a ≤ i) (hii : i+p*n ≤ b) (same : (i-a)%p = 0) :
    sl W i (i+p*n) = copies (sl W a (a+p)) n := by
  induction n with
  | zero => simp [sl, List.drop_take, copies]
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at hii ⊢
    have phase : (i+p*n-a)%p = 0 := by
      rw [show i+p*n-a = i-a+p*n by omega, Nat.add_mul_mod_self_left, same]
    have last := period_slice (i:=i+p*n) (j:=a) (l:=p) hp per hb
      (by omega) hii le_rfl (by omega) (by simpa using phase)
    rw [← sl_join W (Nat.le_add_right i (p*n)) (Nat.le_add_right _ p),
      ih (by omega), last, ← copies_append _ n 1]
    simp [copies]

end EditRadius
