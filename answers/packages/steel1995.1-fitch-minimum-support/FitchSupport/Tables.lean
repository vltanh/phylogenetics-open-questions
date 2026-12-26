import FitchSupport.Transient

namespace FitchSupport
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

local instance (p h : ℕ) (f : ℕ → ℕ) : Decidable (Central p f h) := by
  unfold Central; infer_instance

/-- Finite replay of a candidate row. The entries use saturated positive splits. -/
def Prefix (r H : ℕ) (row : ℕ → ℕ) : Prop :=
  row 0=1 ∧ ∀ k : Fin H, let h := k.val+1
    (∀ z : Fin r, row h ≤ row (h-(z.val+1))+row (h-(r-z.val))) ∧
    (∃ z : Fin r, row h = row (h-(z.val+1))+row (h-(r-z.val)))

instance (r H : ℕ) (row : ℕ → ℕ) : Decidable (Prefix r H row) := by unfold Prefix; infer_instance

theorem prefix_sound {r H f row} (L : Law r f) (ok : Prefix r H row) :
    ∀ h ≤ H, f h = row h := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro bounded
    cases h with
    | zero => exact L.initial.trans ok.1.symm
    | succ h =>
      have entry := ok.2 ⟨h,by omega⟩
      obtain ⟨upper,⟨z,att⟩⟩ := entry
      have previous (i : ℕ) (hi : 0 < i) : f (h+1-i)=row (h+1-i) :=
        ih _ (by omega) (by omega)
      apply le_antisymm
      · let d : Split r := ⟨z.val+1,r-z.val,by omega,by have := z.isLt; omega,
          by have := z.isLt; omega⟩
        have U := L.upper (h+1) (by omega) d
        change f (h+1) ≤ f (h+1-(z.val+1))+f (h+1-(r-z.val)) at U
        rw [previous _ (by omega),previous _ (by have := z.isLt; omega)] at U
        exact U.trans att.ge
      · obtain ⟨d,hd⟩ := L.attain (h+1) (by omega)
        have l := d.left_pos
        have b := d.budget
        have s := d.right_pos
        let w : Fin r := ⟨d.left-1,by omega⟩
        have test := upper w
        change row (h+1) ≤ row (h+1-(w.val+1))+row (h+1-(r-w.val)) at test
        rw [←previous _ (by omega),←previous _ (by have := w.isLt; omega)] at test
        have dw : w.val+1=d.left := by dsimp [w]; omega
        rw [dw] at test
        have K := L.mono (show h+1-(r-w.val)≤h+1-d.right by dsimp [w]; omega)
        omega

private def row2 (h : ℕ) : ℕ :=
  [1, 2, 3, 5][h]?.getD 0

private theorem prefix2 : Prefix 2 3 row2 := by decide

theorem tail2 (L : Law 2 f) : ∀ h ≥ 2, Central 1 f h := by
  have P := prefix_sound L prefix2
  apply certify_tail (by decide) (by decide) L
  intro h h₁ h₂
  unfold Central
  rw [P h (by omega),P (h-1) (by omega),P (h-(1+1)) (by omega)]
  exact (show ∀ k : Fin 4, 2 ≤ k.val → Central 1 row2 k.val by decide) ⟨h,by omega⟩ h₁

private def row4 (h : ℕ) : ℕ :=
  [1, 2, 2, 3, 4, 5, 7][h]?.getD 0

private theorem prefix4 : Prefix 4 6 row4 := by decide

theorem tail4 (L : Law 4 f) : ∀ h ≥ 3, Central 2 f h := by
  have P := prefix_sound L prefix4
  apply certify_tail (by decide) (by decide) L
  intro h h₁ h₂
  unfold Central
  rw [P h (by omega),P (h-2) (by omega),P (h-(2+1)) (by omega)]
  exact (show ∀ k : Fin 7, 3 ≤ k.val → Central 2 row4 k.val by decide) ⟨h,by omega⟩ h₁

private def row6 (h : ℕ) : ℕ :=
  [1, 2, 2, 2, 3, 3, 4, 5, 6, 7, 9, 11][h]?.getD 0

private theorem prefix6 : Prefix 6 11 row6 := by decide

theorem tail6 (L : Law 6 f) : ∀ h ≥ 6, Central 3 f h := by
  have P := prefix_sound L prefix6
  apply certify_tail (by decide) (by decide) L
  intro h h₁ h₂
  unfold Central
  rw [P h (by omega),P (h-3) (by omega),P (h-(3+1)) (by omega)]
  exact (show ∀ k : Fin 12, 6 ≤ k.val → Central 3 row6 k.val by decide) ⟨h,by omega⟩ h₁

theorem fails6 (L : Law 6 f) : ¬ Central 3 f 5 := by
  have P := prefix_sound L prefix6
  unfold Central
  rw [P _ (by decide),P _ (by decide),P _ (by decide)]
  decide

private def row8 (h : ℕ) : ℕ :=
  [1, 2, 2, 2, 2, 3, 3, 4, 4, 5, 6, 7, 8, 9, 11][h]?.getD 0

private theorem prefix8 : Prefix 8 14 row8 := by decide

theorem tail8 (L : Law 8 f) : ∀ h ≥ 7, Central 4 f h := by
  have P := prefix_sound L prefix8
  apply certify_tail (by decide) (by decide) L
  intro h h₁ h₂
  unfold Central
  rw [P h (by omega),P (h-4) (by omega),P (h-(4+1)) (by omega)]
  exact (show ∀ k : Fin 15, 7 ≤ k.val → Central 4 row8 k.val by decide) ⟨h,by omega⟩ h₁

theorem fails8 (L : Law 8 f) : ¬ Central 4 f 6 := by
  have P := prefix_sound L prefix8
  unfold Central
  rw [P _ (by decide),P _ (by decide),P _ (by decide)]
  decide

private def row10 (h : ℕ) : ℕ :=
  [1, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 5, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19][h]?.getD 0

private theorem prefix10 : Prefix 10 22 row10 := by decide

theorem tail10 (L : Law 10 f) : ∀ h ≥ 13, Central 5 f h := by
  have P := prefix_sound L prefix10
  apply certify_tail (by decide) (by decide) L
  intro h h₁ h₂
  unfold Central
  rw [P h (by omega),P (h-5) (by omega),P (h-(5+1)) (by omega)]
  exact (show ∀ k : Fin 23, 13 ≤ k.val → Central 5 row10 k.val by decide) ⟨h,by omega⟩ h₁

theorem fails10 (L : Law 10 f) : ¬ Central 5 f 12 := by
  have P := prefix_sound L prefix10
  unfold Central
  rw [P _ (by decide),P _ (by decide),P _ (by decide)]
  decide

private def row12 (h : ℕ) : ℕ :=
  [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 6, 7, 7, 8, 9, 10, 11, 12, 14, 15, 17, 19, 21,
   23, 26, 29, 32, 36, 40, 44][h]?.getD 0

private theorem prefix12 : Prefix 12 34 row12 := by decide

theorem tail12 (L : Law 12 f) : ∀ h ≥ 23, Central 6 f h := by
  have P := prefix_sound L prefix12
  apply certify_tail (by decide) (by decide) L
  intro h h₁ h₂
  unfold Central
  rw [P h (by omega),P (h-6) (by omega),P (h-(6+1)) (by omega)]
  exact (show ∀ k : Fin 35, 23 ≤ k.val → Central 6 row12 k.val by decide) ⟨h,by omega⟩ h₁

theorem fails12 (L : Law 12 f) : ¬ Central 6 f 22 := by
  have P := prefix_sound L prefix12
  unfold Central
  rw [P _ (by decide),P _ (by decide),P _ (by decide)]
  decide

private def row20 (h : ℕ) : ℕ :=
  [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 6, 6, 7, 7, 7, 8, 8,
   9, 9, 10, 11, 12, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 27, 29, 31, 33, 35, 37, 40,
   43, 46, 49, 52, 56, 60, 64, 68, 72, 77, 83][h]?.getD 0

private theorem prefix20 : Prefix 20 65 row20 := by decide

theorem tail20 (L : Law 20 f) : ∀ h ≥ 46, Central 10 f h := by
  have P := prefix_sound L prefix20
  apply certify_tail (by decide) (by decide) L
  intro h h₁ h₂
  unfold Central
  rw [P h (by omega),P (h-10) (by omega),P (h-(10+1)) (by omega)]
  exact (show ∀ k : Fin 66, 46 ≤ k.val → Central 10 row20 k.val by decide) ⟨h,by omega⟩ h₁

theorem fails20 (L : Law 20 f) : ¬ Central 10 f 45 := by
  have P := prefix_sound L prefix20
  unfold Central
  rw [P _ (by decide),P _ (by decide),P _ (by decide)]
  decide

private def row64 (h : ℕ) : ℕ :=
  [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
   4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8,
   8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 13, 13, 14,
   14, 14, 14, 15, 15, 15, 15, 16, 16, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22,
   23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 34, 35,
   36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58,
   59, 60, 61, 62, 63, 64, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89, 91, 93, 95, 97,
   99, 101, 103, 105, 107, 109, 111, 113, 115, 117, 119, 121, 123][h]?.getD 0

private theorem prefix64 : Prefix 64 222 row64 := by decide

theorem tail64 (L : Law 64 f) : ∀ h ≥ 159, Central 32 f h := by
  have P := prefix_sound L prefix64
  apply certify_tail (by decide) (by decide) L
  intro h h₁ h₂
  unfold Central
  rw [P h (by omega),P (h-32) (by omega),P (h-(32+1)) (by omega)]
  exact (show ∀ k : Fin 223, 159 ≤ k.val → Central 32 row64 k.val by decide) ⟨h,by omega⟩ h₁

theorem fails64 (L : Law 64 f) : ¬ Central 32 f 158 := by
  have P := prefix_sound L prefix64
  unfold Central
  rw [P _ (by decide),P _ (by decide),P _ (by decide)]
  decide

end FitchSupport
