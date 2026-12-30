module

public import BinetCounts.WalkDefs

@[expose] public section
namespace BinetCounts

open Finset

theorem conv_splits (f g : Series) (w : List ℕ) :
    convolution f g w =
      ∑ k ∈ range (w.length+1), f (w.take k) * g (w.drop k) := by
  induction w generalizing f with
  | nil => simp [convolution]
  | cons i w ih =>
    rw [convolution,List.length_cons,sum_range_succ',ih,add_comm]
    simp

theorem conv_add_left (f g z : Series) :
    convolution (f+g) z = convolution f z + convolution g z := by
  funext w
  simp only [Pi.add_apply, conv_splits, add_mul, sum_add_distrib]

theorem conv_add_right (f g z : Series) :
    convolution f (g+z) = convolution f g + convolution f z := by
  funext w
  simp only [Pi.add_apply, conv_splits, mul_add, sum_add_distrib]

theorem conv_mul (c : ℕ) (f g : Series) :
    convolution (fun v => c * f v) g = fun v => c * convolution f g v := by
  funext w
  simp only [conv_splits, mul_assoc, mul_sum]

theorem conv_assoc (f g z : Series) :
    convolution (convolution f g) z = convolution f (convolution g z) := by
  funext w
  induction w generalizing f with
  | nil => simp [convolution,mul_assoc]
  | cons i w ih =>
    rw [convolution,convolution,convolution.eq_2 f (convolution g z),convolution.eq_2 g z]
    have he : (fun u => convolution f g (i :: u)) =
        (fun u => f [] * g (i :: u)) + convolution (fun v => f (i :: v)) g := by
      funext u
      rw [convolution]
      rfl
    rw [he,conv_add_left,Pi.add_apply,ih,conv_mul (f []) (fun v => g (i :: v))]
    ring

variable (F H : ℕ → ℕ)

theorem walk_shift (w : List ℕ) (j : ℕ) :
    walk F H w (j+1) =
      convolution (posPart (continuation F H j)) (continuation F H 0) w := by
  induction w generalizing j with
  | nil => simp [walk,convolution,posPart]
  | cons i w ih =>
    rw [convolution,posPart,zero_mul,zero_add]
    simp only [posPart, continuation]
    rw [conv_splits, walk]
    simp_rw [walk,add_mul,mul_assoc, sum_mul]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, Finset.sum_comm]
    have hx (r : ℕ) : (∑ k ∈ range (w.length+1), walk F H (w.take k) r *
        continuation F H 0 (w.drop k)) = walk F H w (r+1) +
          (if r = 0 then walk F H w 0 else 0) := by
      rw [ih, conv_splits, sum_range_succ', sum_range_succ']
      cases w with
      | nil => simp [posPart, continuation, walk]
      | cons a l => simp [posPart, continuation, walk, ite_mul]
    simp_rw [hx]
    rw [sum_add_distrib, sum_range_succ' (walk F H w) (j+1)]
    simp
theorem unit_left (f : Series) : convolution unitWord f = f := by
  funext w
  cases w with
  | nil => simp [convolution,unitWord]
  | cons i w => simp [convolution,unitWord,conv_splits]

theorem unit_right (f : Series) : convolution f unitWord = f := by
  funext w
  induction w generalizing f with
  | nil => simp [convolution,unitWord]
  | cons i w ih => rw [convolution,ih]; simp [unitWord]

theorem conv_fix_unique (f x y : Series) (hf : f [] = 0)
    (hx : x = f + convolution f x) (hy : y = f + convolution f y) : x = y := by
  funext w
  suffices ∀ n, ∀ v : List ℕ, v.length ≤ n → x v = y v from this w.length w le_rfl
  intro n
  induction n with
  | zero =>
    intro v h
    have hv : v = [] := List.length_eq_zero_iff.mp (by omega)
    subst v
    exact (congrFun hx []).trans ((by simp [convolution,hf] :
      (f + convolution f x) [] = (f + convolution f y) []).trans (congrFun hy []).symm)
  | succ n ih =>
    intro v h
    apply (congrFun hx v).trans
    apply Eq.trans _ (congrFun hy v).symm
    simp only [Pi.add_apply,conv_splits]
    congr 1
    apply sum_congr rfl
    intro k _
    by_cases hk : k = 0
    · simp [hk,hf]
    · rw [ih (v.drop k) (by rw [List.length_drop];omega)]

theorem renew_left :
    posPart (continuation F H 0) = convolution (lowCount F H) (continuation F H 0) := by
  funext w
  cases w with
  | nil => simp [posPart,convolution,lowCount]
  | cons i w =>
    have hs : (fun u => lowCount F H (i :: u)) =
        (fun u => F i * unitWord u) + (fun u => H i * posPart (continuation F H 0) u) := by
      funext u
      cases u <;> simp [lowCount, unitWord, posPart, continuation]
    rw [posPart,convolution,hs,conv_add_left,conv_mul,conv_mul,unit_left,
      Pi.add_apply,← walk_shift]
    simp [lowCount,continuation,walk,add_comm]

theorem renew_right :
    posPart (continuation F H 0) = convolution (continuation F H 0) (lowCount F H) := by
  let R := continuation F H 0
  have he : R = unitWord + posPart R := by
    funext w
    cases w <;> simp [unitWord,posPart,R,continuation,walk]
  refine conv_fix_unique (lowCount F H) _ _ rfl ?_ ?_
  · calc
      posPart R = convolution (lowCount F H) R := renew_left F H
      _ = _ := by
        conv => lhs; arg 2; rw [he]
        rw [conv_add_right,unit_right]
  · calc
      convolution R (lowCount F H) =
        convolution (unitWord + posPart R) (lowCount F H) := congrArg
          (fun f => convolution f (lowCount F H)) he
      _ = _ := by
        rw [conv_add_left,unit_left]
        unfold R
        rw [renew_left,conv_assoc]

theorem walk_recurrence (w : List ℕ) (hw : 2 ≤ w.length) :
    lowCount F H w = ∑ k : Fin (w.length - 1),
      highCount F H (w.take (k.1+1)) * lowCount F H (w.drop (k.1+1)) := by
  have he : lowCount F H w = convolution (highCount F H) (lowCount F H) w := by
    match w with
    | [] => simp at hw
    | [_] => simp at hw
    | a :: b :: v =>
      rw [convolution, highCount, zero_mul, zero_add]
      change H a * walk F H (b :: v) 0 =
        convolution (fun u => H a * continuation F H 0 u) (lowCount F H) (b :: v)
      rw [conv_mul, ← renew_right]
      rfl
  rw [he,conv_splits,sum_range_succ', List.take_zero, highCount, zero_mul, add_zero]
  have hlen : w.length = w.length-1+1 := by omega
  conv => lhs; arg 1; rw [hlen]
  rw [sum_range_succ]
  have heq : w.length - 1 + 1 = w.length := hlen.symm
  simp only [heq, List.drop_length,lowCount,mul_zero,add_zero]
  exact (Fin.sum_univ_eq_sum_range (fun i => highCount F H (w.take (i+1)) *
    lowCount F H (w.drop (i+1))) (w.length-1)).symm

end BinetCounts
