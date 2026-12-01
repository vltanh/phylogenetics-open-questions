import NewtonCounts
import Mathlib.Algebra.MvPolynomial.Monad

namespace CollessCounts
open Finset MvPolynomial
abbrev MarkPolynomial := MvPolynomial ℕ ℚ

/-- Contribution of one admissible unordered split to the substitution operator. -/
noncomputable def splitPolynomial (a b : ℕ) : MarkPolynomial :=
  if digitTotal a + digitTotal b + min a b = digitTotal (a+b) then
    if a=b then C (1/2 : ℚ)*(X a*X b+X a) else X a*X b
  else 0

/-- A universal polynomial substitution computed only from binary digit totals. -/
noncomputable def transfer (s : ℕ) : MarkPolynomial :=
  X s + ∑ i ∈ range (s/2), splitPolynomial (i+1) (s-(i+1))

/-- The coefficient operator applied at most s−1 times for offset s. -/
noncomputable def deltaPoly (p : MarkPolynomial) : MarkPolynomial := bind₁ transfer p - p

def initialValue (s : ℕ) : ℚ := if s≤1 then 1 else 0

private theorem eval_split (A : ℕ → Seq) (h a b : ℕ) :
    aeval (fun m => A m h) (splitPolynomial a b) = splitTerm A a b h := by
  unfold splitPolynomial splitTerm
  split_ifs <;> simp

private theorem eval_transfer {A : ℕ → Seq} (law : CountLaw A) (zero : ∀ h, A 0 h=1) (h s : ℕ) :
    aeval (fun m => A m h) (transfer s) = A s (h+1) := by
  simp only [transfer,map_add,aeval_X,map_sum,eval_split]
  by_cases high : 2≤s
  · have d := congrFun (law.2 s high) h
    simp only [fwdDiff,Finset.sum_apply] at d
    linarith
  · rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
    · simp [zero]
    · simp [law.1]

private theorem evaluate_delta {A : ℕ → Seq} (law : CountLaw A) (zero : ∀ h, A 0 h=1)
    (p : MarkPolynomial) (h : ℕ) :
    aeval (fun m => A m h) (deltaPoly p) =
      fwdDiff 1 (fun j => aeval (fun m => A m j) p) h := by
  have shift : (aeval (fun m => A m h)).comp (bind₁ transfer) =
      aeval (fun m => A m (h+1)) := by
    ext s
    simp [eval_transfer law zero]
  simpa only [deltaPoly,map_sub,AlgHom.comp_apply,fwdDiff] using
    congrArg (fun x : ℚ => x-aeval (fun m => A m h) p) (DFunLike.congr_fun shift p)

private theorem evaluate_iterate {A : ℕ → Seq} (law : CountLaw A) (zero : ∀ h, A 0 h=1)
    (p : MarkPolynomial) (j : ℕ) :
    (fun h => aeval (fun m => A m h) (deltaPoly^[j] p)) =
        (fwdDiff 1)^[j] (fun h => aeval (fun m => A m h) p) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    funext h
    rw [evaluate_delta law zero,ih]

theorem polynomial_coefficient_eq {A : ℕ → Seq} (law : CountLaw A) (zero : ∀ h, A 0 h=1)
    (base : ∀ s, A s 0=initialValue s) (s j : ℕ) :
    aeval initialValue (deltaPoly^[j] (X s)) = coefficient (A s) j := by
  have eval := congrFun (evaluate_iterate law zero (X s) j) 0
  simp only [aeval_X] at eval
  have key : (fun m => A m 0)=initialValue := funext base
  rw [key] at eval
  rw [coefficient_eq]
  exact eval

/-- A closed formula whose right side contains no shape counts at any leaf size. -/
theorem closed_polynomial {A : ℕ → Seq} (law : CountLaw A) (zero : ∀ h, A 0 h=1)
    (base : ∀ s, A s 0=initialValue s) (s h : ℕ) (hs : 1≤s) :
    A s h = ∑ j ∈ range s, h.choose j • aeval initialValue (deltaPoly^[j] (X s)) := by
  rw [count_closed law s h hs]
  apply Finset.sum_congr rfl
  intro j _
  rw [polynomial_coefficient_eq law zero base]

end CollessCounts
