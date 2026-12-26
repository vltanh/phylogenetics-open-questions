module

public import CycleSpectral.Basis
public import CycleSpectral.Entries

open scoped Classical Topology

@[expose] public noncomputable section

namespace CycleSpectral

open Finset Filter Matrix

namespace Audit

structure Z where
  p : ℕ
  n : ℕ

namespace Z

def val (x : Z) := (x.p : ℝ) - x.n

def plus (x y : Z) := Z.mk (Nat.add x.p y.p) (Nat.add x.n y.n)

def minus (x y : Z) := Z.mk (Nat.add x.p y.n) (Nat.add x.n y.p)

def times (a : ℕ) (x : Z) := Z.mk (Nat.mul a x.p) (Nat.mul a x.n)

def prod (x y : Z) := Z.mk (Nat.add (Nat.mul x.p y.p) (Nat.mul x.n y.n))
  (Nat.add (Nat.mul x.p y.n) (Nat.mul x.n y.p))

def absN (x : Z) := bif Nat.ble x.n x.p then Nat.sub x.p x.n else Nat.sub x.n x.p

def zsum (n : ℕ) (f : ℕ → Z) := Z.mk (nsum n fun i => (f i).p) (nsum n fun i => (f i).n)

def lt (x y : Z) := Nat.blt (Nat.add x.p y.n) (Nat.add y.p x.n)

def int (i : ℤ) := Z.mk i.toNat (-i).toNat

lemma plus_val (x y) : val (plus x y) = val x + val y := by
  simp [val,plus];ring

lemma minus_val (x y) : val (minus x y) = val x - val y := by
  simp [val,minus];ring

lemma times_val (a x) : val (times a x) = (a : ℝ) * val x := by
  simp [val,times];ring

lemma prod_val (x y) : val (prod x y) = val x * val y := by
  simp [val,prod];ring

lemma absN_val (x) : (absN x : ℝ) = |val x| := by
  unfold Z.val absN
  simp only [Bool.cond_eq_ite,Nat.ble_eq,Nat.sub_eq]
  split_ifs with h
  · rw [Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  rw [Nat.cast_sub (le_of_not_ge h),abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast le_of_not_ge h))]
  ring

lemma zsum_val (n : ℕ) (f : ℕ → Z) :
    val (zsum n f) = ∑ i : Fin n, val (f i.val) := by
  simp only [val,zsum,nsum_real,sum_sub_distrib]

lemma lt_val (x y : Z) : lt x y = true ↔ val x < val y := by
  simp only [lt,val,Nat.blt_eq,Nat.add_eq]
  rw [← Nat.cast_lt (α := ℝ),Nat.cast_add,Nat.cast_add]
  constructor <;> intro h <;> linarith

end Z

open Z Brooqs

abbrev Table := ℕ → ℕ → Z

def table (data : List (List ℤ)) : Table := fun i j => Z.int ((data[i]?.getD [])[j]?.getD 0)

def vec (d : ℕ) (v : Table) (k : ℕ) (i : Fin d) : ℝ := (v k i.val).val

def lap (d : ℕ) (v : Table) (k i : ℕ) := zsum d fun j =>
  times (coef d i j) (minus (v k i) (v k j))

def gram (d : ℕ) (v : Table) (x k l : ℕ) :=
  zsum d fun i => prod (v k i)
    (minus (lap d v l i) (times (Nat.mul (den d) x) (v l i)))

def idx (d : ℕ) (rev : Bool) (i : ℕ) :=
  bif rev then Nat.sub d (Nat.add i 1) else i

def checkDD (d : ℕ) (v : Table) (x n : ℕ) (rev : Bool) := allN n fun i =>
  let g := fun j => gram d v x (idx d rev i) (idx d rev j)
  let row := nsum n fun j => bif j == i then 0 else absN (g j)
  bif rev then Nat.blt (Nat.add row (g i).n) (g i).p
  else Nat.blt (Nat.add row (g i).p) (g i).n

variable {d : ℕ}

abbrev pop (d : ℕ) := populationF (boundaryPattern d)

lemma den_pos (d : ℕ) : 0 < (den d : ℝ) := by
  simp only [den,scale,Nat.mul_eq,Nat.pow_eq]
  positivity

lemma lap_val (v : Table) (k : ℕ) (i : Fin d) :
    val (lap d v k i.val) = (den d : ℝ) * ((laplacian (pop d) *ᵥ vec d v k) i) := by
  rw [laplacian_mulVec_apply,lap,zsum_val,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [times_val,coef_spec,minus_val,mul_assoc]
  rfl

lemma gram_val (d : ℕ) (v : Table) (x k l : ℕ) :
    val (gram d v x k l) = (den d : ℝ) *
      (vec d v k ⬝ᵥ (laplacian (pop d) *ᵥ vec d v l) - (x : ℝ)*(vec d v k ⬝ᵥ vec d v l)) := by
  rw [gram,zsum_val,dotProduct,dotProduct,mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [prod_val,minus_val,lap_val,times_val,Nat.mul_eq,Nat.cast_mul]
  unfold vec
  ring

lemma gram_row (d : ℕ) (v : Table) (x n : ℕ) (k : ℕ → ℕ) (i : Fin n) :
    ((nsum n fun j => bif j == i.val then 0 else absN (gram d v x (k i.val) (k j))) : ℝ) =
    (den d : ℝ) * ∑ j : Fin n, if j = i then 0 else
      |vec d v (k i.val) ⬝ᵥ (laplacian (pop d) *ᵥ vec d v (k j.val)) -
      (x : ℝ)*(vec d v (k i.val) ⬝ᵥ vec d v (k j.val))| := by
  rw [nsum_real,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Bool.cond_eq_ite,beq_iff_eq,Fin.ext_iff]
  split_ifs
  · simp
  rw [absN_val,gram_val,abs_mul,abs_of_pos (den_pos d)]

lemma upper {v : Table} {x n : ℕ} (a : Spectrum (pop d)) (hn : 1 ≤ n) (hd : n ≤ d)
    (h : checkDD d v x n false = true) : a.val (n-1) < x := by
  refine eigenvalue_lt_of_diagDom (laplacian_isSymm a.symm) a.orth
    (e := fun i => a.val i.val) a.eig a.mono_fin hn hd (fun i => vec d v i.val) _ ?_
  intro i
  have hh := allN_spec h i
  simp only [idx,Bool.cond_false,Nat.blt_eq,Nat.add_eq] at hh
  apply lt_of_mul_lt_mul_left _ (den_pos d).le
  rw [mul_neg, ← gram_val,← gram_row d v x n (fun k => k) i]
  unfold Z.val
  rw [neg_sub, lt_sub_iff_add_lt]
  exact_mod_cast hh

lemma lower {v : Table} {x n : ℕ} (a : Spectrum (pop d)) (hn : 1 ≤ n) (hd : n ≤ d)
    (h : checkDD d v x n true = true) : (x : ℝ) < a.val (d-n) := by
  refine lt_eigenvalue_of_diagDom (laplacian_isSymm a.symm) a.orth
    (e := fun i => a.val i.val) a.eig a.mono_fin hn hd (fun i => vec d v (idx d true i.val)) _ ?_
  intro i
  have hh := allN_spec h i
  simp only [Bool.cond_true,Nat.blt_eq,Nat.add_eq] at hh
  apply lt_of_mul_lt_mul_left _ (den_pos d).le
  rw [← gram_val,← gram_row _ _ _ _ (idx d true)]
  unfold Z.val
  rw [lt_sub_iff_add_lt]
  exact_mod_cast hh

end Audit
end CycleSpectral
