module

public import CycleSpectral.Rows

open scoped Classical Topology

@[expose] public noncomputable section

namespace CycleSpectral

open Finset Filter Matrix

namespace Audit

def nsum (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun k a => Nat.add a (f k)) n

def nprod (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 1 (fun k a => Nat.mul a (f k)) n

def allN (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun k a => a && f k) n

lemma nsum_real (n : ℕ) (f : ℕ → ℕ) :
    (nsum n f : ℝ) = ∑ i : Fin n, (f i.val : ℝ) := by
  rw [← Nat.cast_sum,Fin.sum_univ_eq_sum_range]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ,← ih]; rfl

lemma nprod_real (n : ℕ) (f : ℕ → ℕ) :
    (nprod n f : ℝ) = ∏ i : Fin n, (f i.val : ℝ) := by
  rw [← Nat.cast_prod,Fin.prod_univ_eq_prod_range]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => rw [prod_range_succ,← ih]; rfl

lemma allN_spec {n : ℕ} {f : ℕ → Bool} (h : allN n f = true) :
    ∀ i : Fin n, f i.val = true := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    change (allN n f && f n) = true at h
    rw [Bool.and_eq_true] at h
    intro i
    induction i using Fin.lastCases with
    | last => exact h.2
    | cast i => exact ih h.1 i

def scale (d : ℕ) := Nat.pow 1000000 (Nat.sub d 2)

def numer (d i : ℕ) :=
  bif (i == Nat.sub d 8) || (i == Nat.sub d 6) || (i == Nat.sub d 3) then 10 else 999999

def product (d s b c : ℕ) := nprod (Nat.sub d 2) fun k =>
  bif Nat.ble (Nat.add b s) (Nat.add k 1) && Nat.blt (Nat.add k 1) (Nat.add c s)
  then numer d k else 1000000

def treeN (d s : ℕ) (major : Bool) (a b c e : ℕ) :=
  bif Nat.blt a b && Nat.blt b c && Nat.blt c e then
    bif major then Nat.sub (Nat.mul 3 (scale d)) (Nat.mul 2 (product d s b c))
    else product d s b c
  else 0

variable {d : ℕ}

def prob (s : ℕ) (b c : Fin d) :=
  ∏ k : Fin (d-2), if b.val+s ≤ k.val+1 ∧ k.val+1 < c.val+s then
    (boundaryPattern d).survival k else 1

lemma product_spec (s : ℕ) (b c : Fin d) :
    (product d s b.val c.val : ℝ) = (scale d : ℝ) * prob s b c := by
  unfold product
  rw [nprod_real]
  have hs : (scale d : ℝ) = ∏ _ : Fin (d-2), (1000000 : ℝ) := by
    change ((1000000 ^ (d-2) : ℕ) : ℝ) = _
    simp
  rw [hs,prob,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [numer,boundaryPattern,Bool.cond_eq_ite,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,Nat.ble_eq,Nat.blt_eq,Nat.add_eq,Nat.sub_eq,or_assoc]
  split_ifs <;> norm_num

lemma prob_le (s : ℕ) (b c : Fin d) : prob s b c ≤ 1 := by
  simp only [prob,boundaryPattern]
  apply prod_le_one₀ <;> intro i _ <;> split_ifs <;> norm_num

def tree (s : ℕ) (major : Bool) (a b c e : Fin d) :=
  if a < b ∧ b < c ∧ c < e then
    if major then 1-2*prob s b c/3 else prob s b c/3
  else 0

lemma tree_spec (s : ℕ) (major : Bool) (a b c e : Fin d) :
    (treeN d s major a.val b.val c.val e.val : ℝ) =
      (3*(scale d : ℝ))*tree s major a b c e := by
  have h : 2*product d s b.val c.val ≤ 3*scale d := by
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    rw [product_spec]
    nlinarith [mul_le_mul_of_nonneg_left (prob_le s b c) (Nat.cast_nonneg (α := ℝ) (scale d)),
      Nat.cast_nonneg (α := ℝ) (scale d)]
  simp only [treeN,tree,Bool.cond_eq_ite,Bool.and_eq_true,Nat.blt_eq,Fin.lt_def,and_assoc,
    Nat.sub_eq,Nat.mul_eq]
  split_ifs <;> simp only [Nat.cast_sub h,Nat.cast_mul,Nat.cast_ofNat,product_spec,Nat.cast_zero]
    <;> ring

def oneWay (s : ℕ) (i j : Fin d) :=
  ∑ k, ∑ l, (tree s true i j k l + tree s true k l i j +
    tree s false i k j l + tree s false i k l j +
    tree s false k i j l + tree s false k i l j)

private def takePair (i j x y : Fin d) (z : ℝ) :=
  if i = x then if j = y then z else 0 else 0

private def matchPair (s : ℕ) (i j a b c e : Fin d) :=
    takePair i j a b (tree s true a b c e) + takePair i j c e (tree s true a b c e) +
    takePair i j a c (tree s false a b c e) + takePair i j a e (tree s false a b c e) +
    takePair i j b c (tree s false a b c e) + takePair i j b e (tree s false a b c e)

private lemma sum_matchPair (s : ℕ) (i j : Fin d) :
    (∑ a, ∑ b, ∑ c, ∑ e, matchPair s i j a b c e) = oneWay s i j := by
  simp only [matchPair,takePair,oneWay,sum_add_distrib,
    sum_ite_irrel,sum_const_zero,sum_ite_eq,mem_univ,↓reduceIte]

private lemma parent_match (s : ℕ) (i j a b c e : Fin d) :
    parentTerm (boundaryPattern d) s (rotateIndex i s) (rotateIndex j s) a b c e =
      matchPair s i j a b c e + matchPair s j i a b c e := by
  have hi (u v : Fin d) : rotateIndex u s = rotateIndex v s ↔ u = v := (rotate_injective d s).eq_iff
  by_cases h : a < b ∧ b < c ∧ c < e
  · simp only [parentTerm,samePair,hi,h,matchPair,takePair,tree,↓reduceIte,
      show (∏ k : Fin (d-2), if b.val+s ≤ k.val+1 ∧ k.val+1 < c.val+s then
          (boundaryPattern d).survival k else 1) = prob s b c from rfl]
    grind
  simp [parentTerm,h,matchPair,takePair,tree]

def oneWayN (d s i j : ℕ) :=
  bif Nat.blt i j then nsum d fun k => nsum d fun l =>
  bif Nat.blt k l then
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
    (treeN d s true i j k l) (treeN d s true k l i j))
    (treeN d s false i k j l)) (treeN d s false i k l j))
    (treeN d s false k i j l)) (treeN d s false k i l j)
  else 0 else 0

lemma oneWay_spec (s : ℕ) (i j : Fin d) :
    (oneWayN d s i.val j.val : ℝ) = (3*(scale d : ℝ)) * oneWay s i j := by
  simp only [oneWayN,Bool.cond_eq_ite,Nat.blt_eq,← Fin.lt_def]
  by_cases h : i < j
  · rw [ite_eq_left h,nsum_real,oneWay,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [nsum_real,mul_sum]
    refine sum_congr rfl fun l _ => ?_
    by_cases ht : k < l
    · rw [ite_eq_left (show k.val < l.val from ht)]
      simp only [Nat.add_eq,Nat.cast_add,tree_spec,mul_add]
    rw [ite_eq_right (show ¬k.val < l.val from ht)]
    unfold tree
    split_ifs <;> first | omega | norm_num
  rw [ite_eq_right h,Nat.cast_zero,oneWay]
  have hz (k l : Fin d) : tree s true i j k l + tree s true k l i j +
      tree s false i k j l + tree s false i k l j + tree s false k i j l +
      tree s false k i l j = 0 := by
    unfold tree
    split_ifs <;> first | omega | norm_num
  simp only [hz,sum_const_zero,mul_zero]

def parentN (d s i j : ℕ) := Nat.add (oneWayN d s i j) (oneWayN d s j i)

lemma parent_spec (s : ℕ) (i j : Fin d) :
    (parentN d s i.val j.val : ℝ) = (3*(scale d : ℝ)) *
      parentMatrix (boundaryPattern d) s (rotateIndex i s) (rotateIndex j s) := by
  simp only [parentN,Nat.add_eq,Nat.cast_add,oneWay_spec,parentMatrix,parent_match,
    sum_add_distrib,sum_matchPair,mul_add]

def back (d i : ℕ) := Nat.mod (Nat.sub (Nat.add i d) 1) d

lemma back_spec (i : Fin d) :
    ∃ j : Fin d, j.val = back d i.val ∧ rotateIndex j 1 = i := by
  have : NeZero d := ⟨(lt_of_le_of_lt (Nat.zero_le _) i.isLt).ne'⟩
  let j : Fin d := ⟨back d i.val,Nat.mod_lt _ (NeZero.pos d)⟩
  refine ⟨j,rfl,?_⟩
  apply Fin.ext
  change ((i.val + d - 1) % d + 1) % d = i.val
  rw [Nat.mod_add_mod,Nat.sub_add_cancel (by omega),Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]

def den (d : ℕ) := Nat.mul 15000 (scale d)

def coef (d i j : ℕ) := Nat.add (Nat.mul 4999 (parentN d 0 i j))
  (parentN d 1 (back d i) (back d j))

theorem coef_spec (i j : Fin d) : (coef d i.val j.val : ℝ) =
    (den d : ℝ) * populationF (boundaryPattern d) i j := by
  obtain ⟨x,hx,rx⟩ := back_spec i
  obtain ⟨y,hy,ry⟩ := back_spec j
  have h (k : Fin d) : rotateIndex k 0 = k := Fin.ext (by simp [rotateIndex,Nat.mod_eq_of_lt k.isLt])
  simp only [coef,den,← hx,← hy,Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,parent_spec,h,rx,ry,populationF,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul]
  simp only [boundaryPattern]
  ring

end Audit
end CycleSpectral
