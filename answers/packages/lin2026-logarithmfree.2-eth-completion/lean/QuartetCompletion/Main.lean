module

public import QuartetCompletion.Defs

open scoped BigOperators
@[expose] public noncomputable section
namespace QuartetCompletion

local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem copy_colors_balanced (c : ZMod 3) :
    Fintype.card {q : Fin 4 → ZMod 3 // copyColor q = c} = 27 := by
  classical
  let e : {q : Fin 4 → ZMod 3 // copyColor q = c} ≃ (Fin 3 → ZMod 3) :=
    { toFun := fun q i => q.val i.castSucc
      invFun := fun q =>
        ⟨![q 0, q 1, q 2, c - (q 0 + q 1 + q 2)], by
          simp [copyColor, Fin.sum_univ_succ]
          ring⟩
      left_inv := by
        intro q
        apply Subtype.ext
        funext i
        have h := q.property
        simp [copyColor, Fin.sum_univ_succ] at h
        fin_cases i <;> simp
        calc
          _ = q.val 0 + (q.val 1 + (q.val 2 + q.val 3)) -
                (q.val 0 + q.val 1 + q.val 2) := by rw [h]
          _ = _ := by ring
      right_inv := by
        intro q
        funext i
        fin_cases i <;> rfl }
  rw [Fintype.card_congr e]
  decide

theorem scaffold_colors_balanced (m : ℕ) (c : Fin 3) :
    Fintype.card {i : Fin (3 * m) // scaffoldColor i = c.val} = m := by
  classical
  let e : {i : Fin (3 * m) // scaffoldColor i = c.val} ≃ Fin m :=
    { toFun := fun i => ⟨i.val.val / 3, by have := i.val.isLt; omega⟩
      invFun := fun i =>
        ⟨⟨3 * i.val + c.val, by have := i.isLt; have := c.isLt; omega⟩, by
          change (3 * i.val + c.val) % 3 = c.val
          have := c.isLt
          omega⟩
      left_inv := by
        intro i
        apply Subtype.ext
        apply Fin.ext
        change 3 * (i.val.val / 3) + c.val = i.val.val
        have h : i.val.val % 3 = c.val := i.property
        omega
      right_inv := by
        intro i
        apply Fin.ext
        change (3 * i.val + c.val) / 3 = i.val
        have := c.isLt
        omega }
  rw [Fintype.card_congr e, Fintype.card_fin]

theorem largest_sector_count (a b c : ℕ) (hab : b ≤ a) (hac : c ≤ a) :
    (a + b + c) * (b + c) ≤ 3 * crossSectorPairs a b c := by
  unfold crossSectorPairs
  have h := Nat.mul_le_mul_right (b + c) (show b + c ≤ 2 * a by omega)
  nlinarith

theorem affected_copy_count (s w : ℕ) (hs : 1 ≤ s) (hcap : s ≤ w) :
    2 * affectedCopies s w = s * (s - 1) * (3 * w - 2 * s - 2) := by
  by_cases hone : s = 1
  · norm_num [hone, affectedCopies, Nat.choose]
  obtain ⟨t, ht⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  obtain ⟨x, hx⟩ : ∃ x, w = s + x := ⟨w - s, by omega⟩
  subst w
  subst s
  have h₂ := Nat.choose_succ_right_eq (t + 2) 1
  have h₃ := Nat.choose_succ_right_eq (t + 2) 2
  simp only [Nat.choose_one_right, Nat.reduceAdd] at h₂ h₃
  rw [show t + 2 - 1 = t + 1 by omega] at h₂
  rw [show t + 2 - 2 = t by omega] at h₃
  unfold affectedCopies
  rw [show t + 2 + x - (t + 2) = x by omega,
    show t + 2 - 1 = t + 1 by omega,
    show 3 * (t + 2 + x) - 2 * (t + 2) - 2 = t + 3 * x by omega]
  calc
    _ = 3 * ((t + 2).choose 2 * 2) * x + 2 * ((t + 2).choose 3 * 3) := by ring
    _ = 3 * ((t + 2).choose 2 * 2) * x + ((t + 2).choose 2 * 2) * t := by
      rw [h₃]
      ring
    _ = _ := by rw [h₂]; ring

theorem representative_average (cost : Fin 3 → ℕ) :
    (∑ r : Fin 3, roundOneType cost r) = 3 * (∑ r : Fin 3, cost r) := by
  simp [roundOneType, Finset.mul_sum, Nat.mul_comm]

theorem exact_budget_threshold (v m q missed : ℕ) :
    roundedScore v m q missed ≤ baseline v m q ↔ missed = 0 := by
  unfold roundedScore
  omega

theorem quadratic_taxa_quintic_budget (v m q : ℕ) (hv : 1 ≤ v)
    (hm : m ≤ 27 * v ^ 2 + 3) (hq : q ≤ v.choose 4) :
    3 * v + m ≤ 33 * v ^ 2 ∧ baseline v m q ≤ 600 * v ^ 5 := by
  have h₂ : v ≤ v ^ 2 := by nlinarith [Nat.mul_le_mul_left v hv]
  have h₃ : 1 ≤ v ^ 2 := hv.trans h₂
  have h₄ : v ^ 4 ≤ v ^ 5 := by
    calc
      v ^ 4 = v ^ 4 * 1 := by simp
      _ ≤ v ^ 4 * v := Nat.mul_le_mul_left (v ^ 4) hv
      _ = v ^ 5 := by ring
  have hm' : m ≤ 30 * v ^ 2 := by omega
  have hb := Nat.mul_le_mul hm' (Nat.choose_le_pow v 3)
  have hq' := hq.trans ((Nat.choose_le_pow v 4).trans h₄)
  constructor
  · omega
  · unfold baseline
    have hprod : 30 * v ^ 2 * v ^ 3 = 30 * v ^ 5 := by ring
    rw [hprod] at hb
    rw [Nat.mul_assoc]
    omega

end QuartetCompletion
