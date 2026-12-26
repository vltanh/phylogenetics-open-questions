module
public import Mathlib
@[expose] public noncomputable section
namespace CPExtrema
open Filter Topology
open scoped BigOperators

inductive Tree where | leaf | fork (l r : Tree)
deriving DecidableEq
def allTrees : ℕ → Finset Tree
  | 0 => ∅
  | 1 => {.leaf}
  | n+2 => Finset.univ.biUnion fun i : Fin (n+1) =>
      ((allTrees (i.val+1)).product (allTrees (n+1-i.val))).image
        (fun p => Tree.fork p.1 p.2)
termination_by n => n
decreasing_by all_goals omega
def Tree.rank : Tree → ℕ
  | .leaf => 1
  | .fork l r => (max l.rank r.rank).choose 2 + min l.rank r.rank + 1
def support (n : ℕ) := (allTrees n).image Tree.rank
def low (n : ℕ) := ((support n).toList.min?).getD 0
def high (n : ℕ) := (support n).sup id

def c : ℝ := 11/16
def H (x : ℝ) := x^2+c
def coordinate (x : ℝ) := Real.exp
  (Real.log x + ∑' j : ℕ, (2:ℝ)⁻¹^(j+1) * Real.log (1+c / ((H^[j]) x)^2))
def L (P : ℝ → ℝ) (n : ℕ) : ℝ := (2:ℝ)^((n:ℝ)*P (Real.logb 2 n))
def M (β : ℝ) (n : ℕ) : ℝ := β^(2^n : ℕ)
def MinScale (P : ℝ → ℝ) := Function.Periodic P 1 ∧
  Tendsto (fun n : ℕ => (low n : ℝ)/(2*L P n)) atTop (𝓝 1)
def MaxScale (β : ℝ) := 1<β ∧
  Tendsto (fun n : ℕ => (high n : ℝ)/(2*M β n)) atTop (𝓝 1)

abbrev Poly := Polynomial (Polynomial ℚ)
def x : Poly := Polynomial.X
def y : Poly := Polynomial.C Polynomial.X
def oneHalf : Poly := Polynomial.C (Polynomial.C (1/2 : ℚ))
def evenMap (u : Poly) := oneHalf*(u^2+3*u+2)
def oddMap := oneHalf*(y^2+y)+x+1
def polynomials (bit : Bool) : Poly × Poly :=
  if bit then (oddMap, evenMap y) else (evenMap x, oddMap)
def kernel (bit : Bool) (s t i j : ℕ) : ℚ :=
  let p := polynomials bit
  (((p.1^s * p.2^t).coeff i).coeff j)
abbrev Idx (k : ℕ) := Fin (2^k+1)
abbrev Path (k : ℕ) := Fin (k+1) → Idx k × Idx k
def valid {k : ℕ} (p : Path k) : Prop :=
  (p 0).1.val=0 ∧ (p (Fin.last k)).1.val=1 ∧ (p (Fin.last k)).2.val=0 ∧
  ∀ d, (p d).1.val+(p d).2.val ≤ 2^(k-d.val)
def term (n k : ℕ) (p : Path k) : ℚ := ∏ d : Fin k,
  kernel (n.testBit (k-1-d.val)) (p d.succ).1.val (p d.succ).2.val
    (p d.castSucc).1.val (p d.castSucc).2.val
def finiteSum (n : ℕ) : ℚ := by
  classical
  exact ∑ p : Path (Nat.log2 n), if valid p then term n (Nat.log2 n) p else 0

def residueStep (m : ℕ) (state : ℕ × ℕ) (bit : Bool) : ℕ × ℕ :=
  let (u,v) := state
  let half := (m+1)/2
  let e := fun w : ℕ => ((w^2+3*w+2)*half)%m
  let o := ((v^2+v)*half+u+1)%m
  if bit then (o,e v) else (e u,o)
def bits (n : ℕ) := (List.range (Nat.log2 n)).reverse.map (fun j => n.testBit j)
def residues (n m : ℕ) := (bits n).foldl (residueStep m) (0,1)
end CPExtrema

namespace CPExtremaChallenge
open Filter Topology
open CPExtrema
open scoped BigOperators

theorem low_recurrence (n : ℕ) (hn : 1 ≤ n) :
    low (2*n) = (low n).choose 2 + low n + 1 ∧
    low (2*n+1) = (low (n+1)).choose 2 + low n + 1 := by
  sorry

theorem high_recurrence (n : ℕ) (hn : 1 ≤ n) :
    high (n+1) = (high n).choose 2 + 2 := by
  sorry

theorem max_low_power (n : ℕ) (hn : 2 ≤ n) : high n = 1 + low (2^(n-2)) := by
  sorry

theorem escapeLimit (x : ℝ) (hx : 3/4≤x) :
    Tendsto (fun k : ℕ => ((H^[k]) x)^((2:ℝ)⁻¹^k)) atTop (𝓝 (coordinate x)) ∧
    coordinate (H x)=(coordinate x)^2 := by
  sorry

theorem coordinate_shift_le {a d : ℝ} (ha : 3/4 ≤ a) (hd : 0 ≤ d)
    (h : c ≤ d*(2*a-1)+d^2) : coordinate a ≤ a+d := by
  sorry

theorem roundingGap (x : ℝ) (hx : x=3/4 ∨ 5/4≤x) :
    x<coordinate x ∧ coordinate x<x+1/2 := by
  sorry

theorem coordinate_inverse_error (x : ℝ) (hx : 2 ≤ x) :
    0 ≤ coordinate x-x-c/(2*coordinate x) ∧
      coordinate x-x-c/(2*coordinate x) ≤ 4/(coordinate x)^3 := by
  sorry

theorem minimumFloor (P : ℝ → ℝ) (hP : MinScale P) (n : ℕ) (hn : 1≤n) :
    (low n : ℤ)=⌊2*L P n-1/2⌋ := by
  sorry

theorem maximumFloor (β : ℝ) (hβ : MaxScale β) (n : ℕ) (hn : 2≤n) :
    (high n : ℤ)=⌊2*M β n+1/2⌋ := by
  sorry

theorem additiveCorrections (P : ℝ → ℝ) (β : ℝ) (hp : MinScale P) (hb : MaxScale β) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      |(low n : ℝ)-(2*L P n-1/2-c/L P n)| ≤ C/(L P n)^3 ∧
      |(high n : ℝ)-(2*M β n+1/2-c/M β n)| ≤ C/(M β n)^3 := by
  sorry

theorem modularState (m n : ℕ) (hm : 3 ≤ m) (ho : Odd m) (hn : 1 ≤ n) :
    (residues n m).1 < m ∧ (residues n m).2 < m ∧
      ((residues n m).1+1)%m=low n%m ∧ ((residues n m).2+1)%m=low (n+1)%m := by
  sorry

end CPExtremaChallenge
