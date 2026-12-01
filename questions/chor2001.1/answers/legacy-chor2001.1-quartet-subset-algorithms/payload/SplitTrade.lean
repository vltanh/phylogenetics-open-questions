module

public import QuartetAlgorithms

/-! A finite certificate for the obstruction to additive edge-split scoring. -/
@[expose] public section
namespace QuartetAlgorithms.Trade
open Finset

local instance (k : Nat) : OfNat (Tree Nat) k := ⟨.leaf k⟩
local infixl:65 " ⋈ " => Tree.fork

def topologies : Array (Tree Nat) := #[
  (0 ⋈ ((((1 ⋈ 3) ⋈ 2) ⋈ 4) ⋈ 5)),
  (0 ⋈ (((1 ⋈ (3 ⋈ 5)) ⋈ 2) ⋈ 4)),
  (0 ⋈ (((1 ⋈ 3) ⋈ (2 ⋈ 5)) ⋈ 4)),
  (0 ⋈ ((((1 ⋈ 3) ⋈ 4) ⋈ 5) ⋈ 2)),
  (0 ⋈ ((((1 ⋈ 3) ⋈ 5) ⋈ 4) ⋈ 2)),
  (0 ⋈ (((1 ⋈ 3) ⋈ (4 ⋈ 5)) ⋈ 2)),
  (0 ⋈ (((1 ⋈ 4) ⋈ (3 ⋈ 5)) ⋈ 2)),
  (0 ⋈ (((1 ⋈ (3 ⋈ 4)) ⋈ 2) ⋈ 5)),
  (0 ⋈ (((1 ⋈ 5) ⋈ (3 ⋈ 4)) ⋈ 2)),
  (0 ⋈ ((1 ⋈ ((3 ⋈ 5) ⋈ 4)) ⋈ 2)),
  (0 ⋈ (((1 ⋈ 3) ⋈ (2 ⋈ 4)) ⋈ 5)),
  (0 ⋈ (((1 ⋈ (2 ⋈ 3)) ⋈ 4) ⋈ 5)),
  (0 ⋈ (((1 ⋈ 5) ⋈ (2 ⋈ 3)) ⋈ 4)),
  (0 ⋈ ((1 ⋈ (2 ⋈ (3 ⋈ 5))) ⋈ 4)),
  (0 ⋈ (((1 ⋈ 4) ⋈ (2 ⋈ 3)) ⋈ 5)),
  (0 ⋈ (1 ⋈ (((2 ⋈ 3) ⋈ 4) ⋈ 5))),
  (0 ⋈ (1 ⋈ (((2 ⋈ 3) ⋈ 5) ⋈ 4))),
  (0 ⋈ (1 ⋈ ((2 ⋈ 3) ⋈ (4 ⋈ 5)))),
  (0 ⋈ (1 ⋈ ((2 ⋈ 4) ⋈ (3 ⋈ 5)))),
  (0 ⋈ ((1 ⋈ (2 ⋈ (3 ⋈ 4))) ⋈ 5)),
  (0 ⋈ (1 ⋈ ((2 ⋈ 5) ⋈ (3 ⋈ 4)))),
  (0 ⋈ (1 ⋈ (2 ⋈ ((3 ⋈ 5) ⋈ 4))))]

def label (i : Fin 22) : Tree Nat := topologies[i.val]'(by exact i.isLt)
def signs : Array ℤ := #[1,-1,-1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,-1,-1,1,1,1,1,-1]
def sign (i : Fin 22) : ℤ := signs[i.val]'(by exact i.isLt)

def quartets : Array (Nat × Nat × Nat × Nat) := #[
  (0,1,2,3),(0,2,1,3),(0,3,1,2),(0,1,2,4),(0,2,1,4),
  (0,4,1,2),(0,1,2,5),(0,2,1,5),(0,5,1,2),(0,1,3,4),
  (0,3,1,4),(0,4,1,3),(0,1,3,5),(0,3,1,5),(0,5,1,3),
  (0,1,4,5),(0,4,1,5),(0,5,1,4),(0,2,3,4),(0,3,2,4),
  (0,4,2,3),(0,2,3,5),(0,3,2,5),(0,5,2,3),(0,2,4,5),
  (0,4,2,5),(0,5,2,4),(0,3,4,5),(0,4,3,5),(0,5,3,4),
  (1,2,3,4),(1,3,2,4),(1,4,2,3),(1,2,3,5),(1,3,2,5),
  (1,5,2,3),(1,2,4,5),(1,4,2,5),(1,5,2,4),(1,3,4,5),
  (1,4,3,5),(1,5,3,4),(2,3,4,5),(2,4,3,5),(2,5,3,4)]

def leafMask (q : Nat × Nat × Nat × Nat) (x : Nat) : Mask :=
  if x=q.1 then 1 else if x=q.2.1 then 2 else if x=q.2.2.1 then 4 else if x=q.2.2.2 then 8 else 0

def voteIndicator (i : Fin 22) (j : Fin 45) : ℤ :=
  if separates (leafMask (quartets[j.val]'(by exact j.isLt))) (label i) then 1 else 0

def bits : Tree Nat → Nat
  | .leaf x => 2^x
  | .fork l r => bits l ||| bits r

def hasSide (s : Nat) : Tree Nat → Bool
  | .leaf x => 2^x=s || 63-2^x=s
  | .fork l r => let b := bits l ||| bits r
                 b=s || 63-b=s || hasSide s l || hasSide s r

def splitIndicator (i : Fin 22) (j : Fin 64) : ℤ := if hasSide j.val (label i) then 1 else 0

set_option maxHeartbeats 10000000 in
private theorem quartet_check (j : Fin 45) : ∑ i, sign i * voteIndicator i j =
    if j=0 then 3 else if j=1 then -3 else 0 := by revert j; decide +kernel

set_option maxHeartbeats 10000000 in
private theorem split_check (j : Fin 64) : ∑ i, sign i * splitIndicator i j = 0 := by
  revert j; decide +kernel

private theorem constant_check : ∑ i, sign i = 0 := by decide +kernel

private theorem contract {I J : Type*} [Fintype I] [Fintype J]
    (s : I → ℤ) (F : I → J → ℤ) (a : J → ℝ) :
    (∑ i, (s i : ℝ) * ∑ j, (F i j : ℝ) * a j) =
      ∑ j, ((∑ i, s i * F i j : ℤ) : ℝ) * a j := by
  simp only [mul_sum,Int.cast_sum,Int.cast_mul,sum_mul,mul_assoc]
  rw [sum_comm]

/-- On actual six-leaf binary trees, any edge-additive representation forces the
    coefficients of 01|23 and 02|13 to agree. The 22 signed test trees simultaneously
    cancel all splits, the constant and the contributions of the other quartets. -/
theorem six_taxon_obstruction (w : Fin 45 → ℝ) (v : Fin 64 → ℝ) (c : ℝ)
    (identity : ∀ i : Fin 22, (∑ j, (voteIndicator i j : ℝ)*w j) =
        c + ∑ s, (splitIndicator i s : ℝ)*v s) : w 0 = w 1 := by
  have t : (∑ i : Fin 22, (sign i : ℝ) * (∑ j, (voteIndicator i j : ℝ)*w j)) =
      ∑ i, (sign i : ℝ)*(c + ∑ s, (splitIndicator i s : ℝ)*v s) :=
    Finset.sum_congr rfl (fun i _ => congrArg (fun x : ℝ => (sign i : ℝ)*x) (identity i))
  simp only [mul_add,sum_add_distrib,contract,quartet_check,split_check,Int.cast_zero,zero_mul,sum_const_zero,
    add_zero,←sum_mul,←Int.cast_sum,constant_check] at t
  simp only [Int.cast_ite,Int.cast_ofNat,Int.cast_neg,ite_mul] at t
  simp at t
  have e (x : Fin 45) : (if x = 0 then 3 * w x else if x = 1 then -(3 * w x) else 0) =
      (if x = 0 then 3 * w 0 else 0) + (if x = 1 then -(3 * w 1) else 0) := by
    by_cases a : x = 0 <;> by_cases b : x = 1 <;> simp_all
  simp_rw [e, sum_add_distrib] at t
  simp at t
  linarith

end QuartetAlgorithms.Trade
