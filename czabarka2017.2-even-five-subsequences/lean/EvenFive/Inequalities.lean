import EvenFive.Core

namespace EvenFive

/-- A two- or three-subset cannot straddle a root with fewer than
five leaves in the proportions needed for E₅. -/
theorem cross_zero_of_small (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (hs : a+b≤4) : cross a b=0 := by
  have hA : a≤3 := by omega
  have hB : b≤3 := by omega
  interval_cases a <;> interval_cases b <;>
    norm_num [cross, c2, c3] at *

theorem q5_small (t : RTree) (h : leaves t≤4) : q5 t=0 := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
      have hp := leaves_pos l
      have hq := leaves_pos r
      have hs : leaves l + leaves r≤4 := h
      have hla : leaves l≤4 := by omega
      have hrb : leaves r≤4 := by omega
      simp only [q5]
      rw [ihl hla, ihr hrb, cross_zero_of_small _ _ hp hq hs]
      ring

theorem energy_four (t : RTree) (h : leaves t=4) : energy t=0 := by
  rw [energy, h, P_four, q5_small t (by omega)]
  ring

theorem gap_three (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (hs : a+b=3) : G a b = -(1/21:ℚ) := by
  have hc : (a=1 ∧ b=2) ∨ (a=2 ∧ b=1) := by omega
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [G]

theorem gap_nonneg (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (hs : 4≤a+b) : 0≤G a b := by
  have ha' : (0:ℚ)≤a := by exact_mod_cast (Nat.zero_le a)
  have hb' : (0:ℚ)≤b := by exact_mod_cast (Nat.zero_le b)
  have hc : (0:ℚ)≤7*((a:ℚ)+(b:ℚ))-27 := by
    have h : 27≤7*(a+b) := by omega
    exact_mod_cast h
  unfold G
  positivity

/-- Quantitative gap: any unequal root split of size >=5 costs
strictly more than the entire global n/63 correction. -/
theorem gap_gt_size (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (hab : a≠b) (hs : 5≤a+b) :
    (a+b : ℚ)/63 < G a b := by
  have ha1 : (1:ℚ)≤a := by exact_mod_cast ha
  have hb1 : (1:ℚ)≤b := by exact_mod_cast hb
  have hsum : (5:ℚ)≤(a:ℚ)+(b:ℚ) := by exact_mod_cast hs
  have hsq : (1:ℚ)≤((a:ℚ)-(b:ℚ))^2 := by
    rcases lt_or_gt_of_ne hab with h | h
    · have hd : (a:ℚ)+1≤b := by exact_mod_cast h
      nlinarith [sq_nonneg ((a:ℚ)-(b:ℚ)+1)]
    · have hd : (b:ℚ)+1≤a := by exact_mod_cast h
      nlinarith [sq_nonneg ((a:ℚ)-(b:ℚ)-1)]
  have hprod : ((a:ℚ)+(b:ℚ)-1) ≤ (a:ℚ)*(b:ℚ) := by
    have h := mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)
    nlinarith only [h]
  have hprodpos : (0:ℚ)≤(a:ℚ)*(b:ℚ) :=
    mul_nonneg (by positivity) (by positivity)
  have hsqpos : (0:ℚ)≤((a:ℚ)-(b:ℚ))^2 := sq_nonneg _
  have hfac : (8:ℚ)≤7*((a:ℚ)+(b:ℚ))-27 := by linarith
  have hmul1 : (a:ℚ)*(b:ℚ) ≤ (a:ℚ)*(b:ℚ)*((a:ℚ)-(b:ℚ))^2 := by
    nlinarith [mul_nonneg hprodpos (sub_nonneg.mpr hsq)]
  have hmul2 : 8*((a:ℚ)*(b:ℚ)*((a:ℚ)-(b:ℚ))^2) ≤
      (a:ℚ)*(b:ℚ)*((a:ℚ)-(b:ℚ))^2*(7*((a:ℚ)+(b:ℚ))-27) := by
    have hn : (0:ℚ)≤(a:ℚ)*(b:ℚ)*((a:ℚ)-(b:ℚ))^2 :=
      mul_nonneg hprodpos hsqpos
    nlinarith [mul_nonneg hn (sub_nonneg.mpr hfac)]
  have hn : (4:ℚ)*((a:ℚ)+(b:ℚ)) < 8*((a:ℚ)+(b:ℚ)-1) := by linarith
  unfold G
  have hcast : ((a+b:ℕ):ℚ) = (a:ℚ)+(b:ℚ) := by push_cast; ring
  rw [hcast]
  nlinarith only [hprod,hmul1,hmul2,hn]

/-- The sole negative energy is at the three-leaf shape. -/
theorem energy_small (t : RTree) (hs : leaves t≤3) :
    energy t = if leaves t=3 then -(1/21:ℚ) else 0 := by
  induction t with
  | leaf => norm_num [energy, leaves, q5, P]
  | node l r ihl ihr =>
      have hp := leaves_pos l
      have hq := leaves_pos r
      have hla : leaves l≤2 := by simp only [leaves] at hs; omega
      have hrb : leaves r≤2 := by simp only [leaves] at hs; omega
      rw [energy_split, ihl (by omega), ihr (by omega)]
      have hcl : leaves l≠3 := by omega
      have hcr : leaves r≠3 := by omega
      simp only [if_neg hcl, if_neg hcr, zero_add]
      obtain ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ :
          (leaves l=1 ∧ leaves r=1) ∨
          (leaves l=1 ∧ leaves r=2) ∨
          (leaves l=2 ∧ leaves r=1) := by omega
      · simp [leaves, h1,h2,G]
      · simp [leaves, h1,h2,G]; norm_num
      · simp [leaves, h1,h2,G]; norm_num

theorem energy_lower (t : RTree) : -(leaves t : ℚ)/63≤energy t := by
  induction t with
  | leaf => norm_num [energy, P, leaves, q5]
  | node l r ihl ihr =>
      have hp := leaves_pos l
      have hq := leaves_pos r
      by_cases hs : leaves (.node l r)≤3
      · rw [energy_small (.node l r) hs]
        have hn : 2≤leaves (.node l r) := by simp [leaves]; omega
        by_cases h3 : leaves (.node l r)=3
        · simp [h3]
        · have h2 : leaves (.node l r)=2 := by omega
          simp [h2,h3]
      · have h4 : 4≤leaves l+leaves r := by
          simpa only [leaves] using
            (Nat.le_of_lt_succ (by omega : 3<leaves (.node l r)))
        have hg := gap_nonneg _ _ hp hq h4
        rw [energy_split]
        simp only [leaves]
        push_cast
        linarith

theorem global_five_bound (t : RTree) :
    q5 t ≤ P (leaves t) + (leaves t : ℚ)/63 := by
  have h := energy_lower t
  unfold energy at h
  linarith

end EvenFive
