import Mathlib

/-!
The actual circular split matrix and its inverse.  Taxa are 0,...,n-1;
the split indexed by i < j has interval side (i,j].  No spectral property
or reconstruction identity is assumed in the definitions.
-/
noncomputable section
open scoped BigOperators

namespace NeighborConditioning

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def secondCompound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Pair n) (Pair n) ℂ := fun p q =>
  M p.1.1 q.1.1 * M p.1.2 q.1.2 - M p.1.1 q.1.2 * M p.1.2 q.1.1

def C (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun i j =>
  (if j = i then 1 else 0) - (if j.val = i.val + 1 then 1 else 0) +
    (if i.val + 1 = n ∧ j.val = 0 then 1 else 0)

def B (n : ℕ) : Matrix (Pair n) (Pair n) ℂ :=
  (1 / 2 : ℂ) • secondCompound (C n)

def splitSign {n : ℕ} (s : Pair n) (x : Fin n) : ℂ :=
  if s.1.1 < x ∧ x ≤ s.1.2 then 1 else -1

def splitDistance {n : ℕ} (s : Pair n) (x y : Fin n) : ℂ :=
  (1 - splitSign s x * splitSign s y) / 2

def A (n : ℕ) : Matrix (Pair n) (Pair n) ℂ :=
  fun p s => splitDistance s p.1.1 p.1.2

def next {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, hn⟩

def mixed {n : ℕ} (hn : 0 < n) (D : Fin n → Fin n → ℂ) (p : Pair n) : ℂ :=
  (D p.1.1 p.1.2 + D (next hn p.1.1) (next hn p.1.2) -
    D p.1.1 (next hn p.1.2) - D (next hn p.1.1) p.1.2) / 2

def delta {n : ℕ} (x y : Fin n) : ℂ := if x = y then 1 else 0

def pairBasis {n : ℕ} (q : Pair n) (x y : Fin n) : ℂ :=
  delta x q.1.1 * delta y q.1.2 + delta x q.1.2 * delta y q.1.1

def alternatingBasis {n : ℕ} (q : Pair n) (x y : Fin n) : ℂ :=
  delta x q.1.1 * delta y q.1.2 - delta x q.1.2 * delta y q.1.1

theorem splitDistance_is_separation {n : ℕ} (s : Pair n) (x y : Fin n) :
    splitDistance s x y =
      if (s.1.1 < x ∧ x ≤ s.1.2) ↔ (s.1.1 < y ∧ y ≤ s.1.2) then 0 else 1 := by
  classical
  unfold splitDistance splitSign
  split_ifs <;> norm_num <;> first | ring1 | tauto

@[simp] theorem splitDistance_self {n : ℕ} (s : Pair n) (x : Fin n) :
    splitDistance s x x = 0 := by
  rw [splitDistance_is_separation]
  simp

theorem splitDistance_symm {n : ℕ} (s : Pair n) (x y : Fin n) :
    splitDistance s x y = splitDistance s y x := by
  unfold splitDistance
  ring

theorem splitSign_jump {n : ℕ} (hn : 0 < n) (s : Pair n) (i : Fin n) :
    splitSign s i - splitSign s (next hn i) =
      if i = s.1.1 then -2 else if i = s.1.2 then 2 else 0 := by
  classical
  have hs := s.2
  have hi := i.2
  have ha := s.1.1.2
  have hb := s.1.2.2
  unfold next
  change s.1.1.val < s.1.2.val at hs
  split <;> simp only [splitSign, Fin.lt_def, Fin.le_def, Fin.ext_iff, Fin.val_mk]
    <;> split_ifs <;> norm_num <;> omega

theorem mixed_split_factor {n : ℕ} (hn : 0 < n) (s p : Pair n) :
    mixed hn (splitDistance s) p =
      -(splitSign s p.1.1 - splitSign s (next hn p.1.1)) *
        (splitSign s p.1.2 - splitSign s (next hn p.1.2)) / 4 := by
  unfold mixed splitDistance
  ring

theorem mixed_split {n : ℕ} (hn : 0 < n) (s p : Pair n) :
    mixed hn (splitDistance s) p = if p = s then 1 else 0 := by
  classical
  rw [mixed_split_factor, splitSign_jump, splitSign_jump]
  have hs := s.2
  have hp := p.2
  by_cases h : p = s
  · subst p
    simp [ne_of_lt hs, ne_of_gt hs] <;> norm_num
  · have hcoord : ¬ (p.1.1 = s.1.1 ∧ p.1.2 = s.1.2) := by
      rintro ⟨h₁, h₂⟩
      apply h
      exact Subtype.ext (Prod.ext h₁ h₂)
    simp only [h, if_false]
    split_ifs <;> norm_num at * <;> omega

theorem pairBasis_eq_alternating {n : ℕ} (q : Pair n) (x y : Fin n)
    (hxy : x ≤ y) : pairBasis q x y = alternatingBasis q x y := by
  classical
  have hq := q.2
  unfold pairBasis alternatingBasis delta
  split_ifs <;> norm_num at * <;> omega

theorem pairBasis_eq_neg_alternating {n : ℕ} (q : Pair n) (x y : Fin n)
    (hyx : y ≤ x) : pairBasis q x y = -alternatingBasis q x y := by
  classical
  have hq := q.2
  unfold pairBasis alternatingBasis delta
  split_ifs <;> norm_num at * <;> omega

theorem C_row_nonwrap {n : ℕ} (hn : 0 < n) (i x : Fin n)
    (hi : i.val + 1 < n) : C n i x = delta i x - delta (next hn i) x := by
  classical
  have hilast : ¬ i.val + 1 = n := by omega
  have heq : (x.val = i.val + 1) ↔ x = (⟨i.val + 1, hi⟩ : Fin n) := by
    constructor
    · intro h; exact Fin.ext h
    · intro h; simpa using congrArg Fin.val h
  simp [C, delta, next, hi, hilast, heq, eq_comm]

theorem C_row_wrap {n : ℕ} (hn : 0 < n) (i x : Fin n)
    (hi : i.val + 1 = n) : C n i x = delta i x + delta (next hn i) x := by
  classical
  have hlt : ¬ i.val + 1 < n := by omega
  have hne : ¬ x.val = i.val + 1 := by have hx := x.2; omega
  have hzero : x.val = 0 ↔ x = (⟨0, hn⟩ : Fin n) := by
    constructor
    · intro h; exact Fin.ext h
    · intro h; simpa using congrArg Fin.val h
  have hx : n ≠ x.val := ne_of_gt x.isLt
  simp [C, delta, next, hi, hlt, hne, hzero, eq_comm, hx]

theorem B_eq_mixed_basis {n : ℕ} (hn : 0 < n) (p q : Pair n) :
    B n p q = mixed hn (pairBasis q) p := by
  classical
  have hp := p.2
  have hib : p.1.1.val + 1 < n := by have hj := p.1.2.2; omega
  have hil : p.1.1 ≤ p.1.2 := le_of_lt hp
  have hinj : next hn p.1.1 ≤ p.1.2 := by
    simp only [next, dif_pos hib]
    change p.1.1.val + 1 ≤ p.1.2.val
    omega
  by_cases hjb : p.1.2.val + 1 < n
  · have hnn : next hn p.1.1 ≤ next hn p.1.2 := by
      simp only [next, dif_pos hib, dif_pos hjb]
      change p.1.1.val + 1 ≤ p.1.2.val + 1
      omega
    have hin : p.1.1 ≤ next hn p.1.2 := by
      simp only [next, dif_pos hjb]
      change p.1.1.val ≤ p.1.2.val + 1
      omega
    rw [B, Matrix.smul_apply, smul_eq_mul]
    unfold secondCompound mixed
    simp only [
      C_row_nonwrap hn _ _ hib, C_row_nonwrap hn _ _ hjb,
      pairBasis_eq_alternating q _ _ hil,
      pairBasis_eq_alternating q _ _ hnn,
      pairBasis_eq_alternating q _ _ hin,
      pairBasis_eq_alternating q _ _ hinj,
      alternatingBasis]
    ring
  · have hjlast : p.1.2.val + 1 = n := by have hj := p.1.2.2; omega
    have hni : next hn p.1.2 ≤ p.1.1 := by
      simp only [next, dif_neg hjb]
      change (0 : ℕ) ≤ p.1.1.val
      omega
    have hnn : next hn p.1.2 ≤ next hn p.1.1 := by
      simp only [next, dif_neg hjb, dif_pos hib]
      change (0 : ℕ) ≤ p.1.1.val + 1
      omega
    rw [B, Matrix.smul_apply, smul_eq_mul]
    unfold secondCompound mixed
    simp only [
      C_row_nonwrap hn _ _ hib, C_row_wrap hn _ _ hjlast,
      pairBasis_eq_alternating q _ _ hil,
      pairBasis_eq_neg_alternating q _ _ hnn,
      pairBasis_eq_neg_alternating q _ _ hni,
      pairBasis_eq_alternating q _ _ hinj,
      alternatingBasis]
    ring

theorem pairBasis_at_ordered {n : ℕ} (p q : Pair n) :
    pairBasis q p.1.1 p.1.2 = if q = p then 1 else 0 := by
  classical
  have hp := p.2
  have hq := q.2
  have heq : q = p ↔ q.1.1 = p.1.1 ∧ q.1.2 = p.1.2 := by
    constructor
    · intro h; subst q; exact ⟨rfl, rfl⟩
    · rintro ⟨h₁,h₂⟩; exact Subtype.ext (Prod.ext h₁ h₂)
  unfold pairBasis delta
  simp only [heq]
  split_ifs <;> norm_num at * <;> omega

theorem pairBasis_symm {n : ℕ} (p : Pair n) (x y : Fin n) :
    pairBasis p x y = pairBasis p y x := by unfold pairBasis; ring

@[simp] theorem pairBasis_self {n : ℕ} (p : Pair n) (x : Fin n) :
    pairBasis p x x = 0 := by
  classical
  have hp := p.2
  unfold pairBasis delta
  split_ifs <;> norm_num at * <;> omega

theorem split_basis_expansion {n : ℕ} (s : Pair n) (x y : Fin n) :
    (∑ q : Pair n, pairBasis q x y * A n q s) = splitDistance s x y := by
  classical
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · let p : Pair n := ⟨(x,y),hxy⟩
    change (∑ q : Pair n, pairBasis q p.1.1 p.1.2 * A n q s) = A n p s
    simp_rw [pairBasis_at_ordered]
    simp
  · subst y
    simp
  · let p : Pair n := ⟨(y,x),hyx⟩
    simp_rw [pairBasis_symm _ x y]
    rw [splitDistance_symm s x y]
    change (∑ q : Pair n, pairBasis q p.1.1 p.1.2 * A n q s) = A n p s
    simp_rw [pairBasis_at_ordered]
    simp

theorem B_mul_A {n : ℕ} (hn : 0 < n) : B n * A n = 1 := by
  classical
  ext p s
  simp only [Matrix.mul_apply]
  simp_rw [B_eq_mixed_basis hn]
  calc
    (∑ q : Pair n, mixed hn (pairBasis q) p * A n q s) =
        mixed hn (fun x y => ∑ q : Pair n, pairBasis q x y * A n q s) p := by
      simp only [mixed, add_mul, sub_mul, div_mul_eq_mul_div,
        ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = mixed hn (splitDistance s) p := by
      congr 1
      funext x y
      exact split_basis_expansion s x y
    _ = if p = s then 1 else 0 := mixed_split hn s p
    _ = (1 : Matrix (Pair n) (Pair n) ℂ) p s := by simp [Matrix.one_apply]

theorem A_mul_B {n : ℕ} (hn : 0 < n) : A n * B n = 1 :=
  mul_eq_one_comm.mp (B_mul_A hn)

/-! Real matrices used by the NNLS checker, with an exact complexification
bridge to the matrices above.  No inverse hypothesis is built into them. -/

def realC (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  (if j = i then 1 else 0) - (if j.val = i.val + 1 then 1 else 0) +
    (if i.val + 1 = n ∧ j.val = 0 then 1 else 0)

def realB (n : ℕ) : Matrix (Pair n) (Pair n) ℝ := fun p q =>
  (1 / 2 : ℝ) *
    (realC n p.1.1 q.1.1 * realC n p.1.2 q.1.2 -
      realC n p.1.1 q.1.2 * realC n p.1.2 q.1.1)

def realA (n : ℕ) : Matrix (Pair n) (Pair n) ℝ := fun p s =>
  if (s.1.1 < p.1.1 ∧ p.1.1 ≤ s.1.2) ↔
      (s.1.1 < p.1.2 ∧ p.1.2 ≤ s.1.2) then 0 else 1

@[simp] theorem ofReal_realC (n : ℕ) (i j : Fin n) :
    (realC n i j : ℂ) = C n i j := by
  classical
  unfold realC C
  split_ifs <;> norm_num

@[simp] theorem ofReal_realB (n : ℕ) (p q : Pair n) :
    (realB n p q : ℂ) = B n p q := by
  simp [realB, B, secondCompound, Matrix.smul_apply, smul_eq_mul]

@[simp] theorem ofReal_realA (n : ℕ) (p s : Pair n) :
    (realA n p s : ℂ) = A n p s := by
  classical
  change (realA n p s : ℂ) = splitDistance s p.1.1 p.1.2
  rw [splitDistance_is_separation]
  simp [realA, apply_ite]

theorem realB_mul_realA {n : ℕ} (hn : 0 < n) : realB n * realA n = 1 := by
  classical
  ext p s
  apply Complex.ofReal_injective
  have h := congrArg (fun M : Matrix (Pair n) (Pair n) ℂ => M p s) (B_mul_A hn)
  simpa only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    ofReal_realB, ofReal_realA, Matrix.one_apply, apply_ite,
    Complex.ofReal_one, Complex.ofReal_zero] using h

theorem realA_mul_realB {n : ℕ} (hn : 0 < n) : realA n * realB n = 1 :=
  mul_eq_one_comm.mp (realB_mul_realA hn)

end NeighborConditioning
