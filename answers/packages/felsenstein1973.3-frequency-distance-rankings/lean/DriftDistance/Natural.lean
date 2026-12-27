module
public import DriftDistance.Defs
@[expose] public noncomputable section
namespace DriftDistance
open Finset
variable {N : ℕ}

def unitD (N : ℕ) := N^N
def numA (i j : Count N) := N.choose j.val*i.val^j.val*(N-i.val)^(N-j.val)
def numP : ℕ → Count N → Count N → ℕ
 | 0,i,j => if i=j then 1 else 0
 | n+1,i,j => ∑ h,numP n i h*numA h j

def numPr (r : Count N) (T t : ℕ) (v : Obs (Count N)) (i : I) : ℕ :=
  numP T r (v.out i)*∑ h,numP (T-t) r h*numP t h (v.left i)*numP t h (v.right i)

def profNum (v : Obs (Count 14)) (i : I) := univ.sup fun r : Count 14 =>
  max (numPr r 2 1 v i * unitD 14 ^ 3)
    (max (numPr r 3 1 v i * unitD 14) (numPr r 3 2 v i))
def nbest (f : I → ℕ) := univ.filter fun i => ∀ j,f j ≤ f i

theorem rationalP (n : ℕ) (i j : Count N) : P n i j = (numP n i j : ℚ) / unitD N ^ n := by
  induction n generalizing i j with
  | zero => simp [P,numP]
  | succ n ih =>
    rw [P,numP,Nat.cast_sum,sum_div]
    refine sum_congr rfl fun h _ => ?_
    rw [ih,trans,div_mul_div_comm,pow_succ,Nat.cast_mul (numP n i h) (numA h j)]
    rfl

theorem rationalPr (r : Count N) (T t : ℕ) (v : Obs (Count N)) (i : I) (ht : t ≤ T) :
    Pr r T t v i = (numPr r T t v i : ℚ)/unitD N ^ (2*T+t) := by
  rw [Pr,numPr,Nat.cast_mul,Nat.cast_sum]
  simp_rw [rationalP,div_mul_div_comm,←sum_div]
  rw [div_mul_div_comm,←pow_add,←pow_add,←pow_add,show T+(T-t+t+t) = 2*T+t by omega]
  simp

theorem bestNat (L : I → ℚ) (f : I → ℕ) (c : ℚ) (hc : 0 < c) (h : ∀ i,L i = (f i:ℚ)/c) :
    best L = nbest f := by
  ext i
  simp [best,nbest,h,div_le_div_iff_of_pos_right hc]
end DriftDistance
