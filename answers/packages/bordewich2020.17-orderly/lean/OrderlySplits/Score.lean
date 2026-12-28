module
public import OrderlySplits.Sides
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

def fork (d : α → α → ℝ) (a b c : α) := d a b + d a c - d b c

variable {a b c d : α} {w : Finset α → ℝ}

omit [Fintype α] in
theorem fork_cut (S : Finset α) (a b c : α) :
    fork (cut S) a b c = if (b ∈ S ↔ c ∈ S) ∧ ¬(a ∈ S ↔ b ∈ S) then 2 else 0 := by
  unfold fork cut
  grind

omit [Fintype α] in
theorem fork_sum (F : System α) (w : Finset α → ℝ) (a b c : α) :
    fork (weighted F w) a b c = ∑ S ∈ F, w S * fork (cut S) a b c := by
  simp only [fork,weighted,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]

theorem delta_sum (d : α → α → ℝ) (x y : α) :
    delta d x y = ∑ u : α, ∑ v : α, cut (strictSide d u v) x y := by
  apply sum_congr rfl
  intro u _
  rw [sum_erase_eq_sub (mem_univ _)]
  have h : strictSide d u u = ∅ := by simp [strictSide]
  simp [h]

theorem fork_point (p : partition4 A B C D) (i : a ∈ A) (j : b ∈ B) (k : c ∈ C)
    (u v : α) :
    fork (cut (strictSide (cut (A ∪ B) + cut (A ∪ C)) u v)) a b c =
      if u ∈ A then (if v ∈ D then 2 else 0) else 0 := by
  have aa := part_unique p i
  have bb := part_unique (part_flip p) j
  have cc := part_unique (part_flip (part_swap p)) k
  have m := parts p u
  have n := parts p v
  rw [fork_cut]
  simp only [strictSide,mem_filter,mem_univ,true_and,Pi.add_apply,cut,mem_union,
    i,j,k,aa.1,aa.2.1,bb.1,bb.2.2,cc.1,cc.2.2]
  grind

theorem fork_total (p : partition4 A B C D) (i : a ∈ A) (j : b ∈ B) (k : c ∈ C) :
    fork (delta (cut (A ∪ B) + cut (A ∪ C))) a b c = 2 * (↑(A.card * D.card) : ℝ) := by
  unfold fork
  simp only [delta_sum,← sum_add_distrib,← sum_sub_distrib]
  have q : ∀ u v, fork (cut (strictSide (cut (A ∪ B) + cut (A ∪ C)) u v)) a b c =
      if u ∈ A then (if v ∈ D then 2 else 0) else 0 := fork_point p i j k
  calc
    _ = ∑ u : α, ∑ v : α, if u ∈ A then (if v ∈ D then (2:ℝ) else 0) else 0 :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => q _ _
    _ = 2 * (↑(A.card * D.card) : ℝ) := by
      simp only [sum_ite_irrel,sum_const_zero,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,Nat.cast_mul]
      ring

theorem constant_on (h : delta (cut S + cut T) = weighted F w)
    (n : ∀ U ∈ F, 0 ≤ w U) (i : U ∈ F) (l : 0 < w U)
    (s : a ∈ S ↔ b ∈ S) (t : a ∈ T ↔ b ∈ T) : a ∈ U ↔ b ∈ U := by
  have k : delta (cut S + cut T) a b = 0 := by
    apply sum_eq_zero
    intro u _
    apply sum_eq_zero
    intro v _
    apply cut_zero.mpr
    rw [strictSide,mem_filter,mem_filter]
    simp only [mem_univ,Pi.add_apply,cut,s,t]
  rw [h,weighted] at k
  by_contra m
  have p : 0 < w U * cut U a b := by rw [cut_one.mpr m,mul_one];exact l
  exact (p.trans_le (single_le_sum (f := fun W => w W * cut W a b)
    (fun W j => mul_nonneg (n W j) (cut_nonneg W a b)) i)).ne k.symm

end OrderlySplits
