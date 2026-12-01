module
public import Mathlib

public noncomputable section
namespace DepthMin
open scoped BigOperators
structure Shape where
  code : List ℕ
  depths : List ℕ
  binary : Bool
  deriving DecidableEq

def leaf : Shape := ⟨[1,0],[0],true⟩
def graft (cs : List Shape) : Shape :=
  let words := (cs.map Shape.code).mergeSort (· ≤ ·)
  let ds := ((cs.flatMap Shape.depths).map Nat.succ).mergeSort (· ≤ ·)
  ⟨1::(words.flatten++[0]),ds,decide (cs.length=2) && cs.all Shape.binary⟩
def shapesAt : ℕ → ℕ → Finset Shape
  | 0,n => if n=1 then {leaf} else ∅
  | h+1,n => by
    classical
    if n=1 then exact {leaf}
    else
      let sub := (Finset.Ico 1 n).biUnion (shapesAt h)
      exact (Finset.Icc 2 n).biUnion fun k =>
        ((Fintype.piFinset (fun _ : Fin k => sub)).image
          (fun c => graft (List.ofFn c))).filter (fun t => t.depths.length=n)
def domain (bin : Bool) (n : ℕ) := (shapesAt n n).filter (fun t => !bin || t.binary)
def num (p : List ℕ) : ℕ := p.length*(p.map (fun x => x*x)).sum-p.sum^2
def variance (p : List ℕ) : ℚ := (num p : ℚ)/(p.length : ℚ)^2
def minimizers (bin : Bool) (n : ℕ) : Finset Shape := by
  classical
  exact (domain bin n).filter (fun t => ∀ u ∈ domain bin n, num t.depths ≤ num u.depths)
structure Typ where
  H : ℕ
  deficits : Finset ℕ
  deriving DecidableEq
def candidates (m : ℕ) : Finset Typ :=
  ({m+1,m+2} : Finset ℕ).biUnion (fun H =>
    (Finset.Icc 5 (H-2)).powerset.image (fun I => ⟨H,I⟩))
def c (t : Typ) : ℤ := (2 : ℤ)^t.H - ∑ i ∈ t.deficits, ((2 : ℤ)^i-1)
def b (t : Typ) : ℤ := ∑ i ∈ t.deficits, (i : ℤ)
def slope (t : Typ) : ℤ := 3*c t + ∑ i ∈ t.deficits, ((i : ℤ)^2+2*i)
def intercept (t : Typ) : ℤ := (c t+b t)^2
def feasible (n : ℕ) (t : Typ) : Prop :=
  c t+t.deficits.card < 2*(n : ℤ) ∧ (n : ℤ) ≤ c t
def active (m n : ℕ) : Finset Typ := by
  classical
  let cs := (candidates m).filter (feasible n)
  exact cs.filter (fun t => ∀ s ∈ cs, ¬ ((slope s-slope t)*n < intercept s-intercept t))
def profile (n : ℕ) (t : Typ) : List ℕ :=
  let u := (c t-n).toNat
  let v := (2*(n : ℤ)-c t-t.deficits.card).toNat
  (((t.deficits.toList.map (fun i => t.H-i))++List.replicate u (t.H-1)++
    List.replicate v t.H).mergeSort (· ≤ ·))
def value (m n : ℕ) : ℚ :=
  (∑ t ∈ active m n, ((slope t*n-intercept t-2*(n : ℤ)^2 : ℤ) : ℚ))/
    ((n : ℚ)^2*(active m n).card)
def countProfile (p : List ℕ) := ((domain true p.length).filter (fun t => t.depths=p)).card
def subProfiles (n : ℕ) : Finset (List ℕ) :=
  (Finset.Ico 1 n).biUnion (fun j => (domain true j).image Shape.depths)
def pairProfile (a b : List ℕ) : List ℕ := ((a++b).map Nat.succ).mergeSort (· ≤ ·)
def pairSum (p : List ℕ) : ℕ := by
  classical
  let ps := subProfiles p.length
  exact ∑ a ∈ ps, ∑ b ∈ ps, if a≤b ∧ pairProfile a b=p then
    (if a=b then (countProfile a+1).choose 2 else countProfile a*countProfile b) else 0
def forest (s : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact ∑ a : Fin n → Fin (n+1), if (∑ j : Fin n, (j.val+1)*(a j).val)=n then
    ∏ j : Fin n, (s (j.val+1)+(a j).val-1).choose (a j).val else 0
def equalLevel : ℕ → ℕ → ℕ
  | 0,n => if n=1 then 1 else 0
  | h+1,n => if n=0 then 0 else forest (equalLevel h) n-equalLevel h n
end DepthMin

namespace DepthMinChallenge
open DepthMin Filter Topology
open scoped BigOperators

theorem profileCriterion (m n : ℕ) (hn : 2^m<n ∧ n<2^(m+1)) (t : Shape) (ht : t ∈ domain true n) : t ∈ minimizers true n ↔ ∃ a ∈ active m n, t.depths=profile n a := by
  sorry

theorem explicitMinimum (m n : ℕ) (hn : 2^m<n ∧ n<2^(m+1)) : (active m n).Nonempty ∧ (∀ t ∈ minimizers true n, variance t.depths=value m n) := by
  sorry

theorem binaryPower (m : ℕ) : (minimizers true (2^m)).card=1 ∧ ∀ t ∈ minimizers true (2^m), num t.depths=0 := by
  sorry

theorem countRecursion (p : List ℕ) (hp : 2≤p.length) : countProfile p=pairSum p := by
  sorry

theorem binaryCount (m n : ℕ) (hn : 2^m<n ∧ n<2^(m+1)) : (minimizers true n).card=∑ t ∈ active m n, countProfile (profile n t) := by
  sorry

theorem arbitraryCount (n : ℕ) (hn : 1≤n) : (minimizers false n).card=∑ h ∈ Finset.range (Nat.log2 n+1), equalLevel h n := by
  sorry

theorem firstNonbalancedExample : (minimizers true 184).card=26463 ∧ ∀ t ∈ minimizers true 184, num t.depths=8055 := by
  sorry

theorem fixedDeficit (r : ℕ) (hr : 1≤r) : ∃ P : Polynomial ℚ, ∃ h₀ : ℕ, ∀ h : ℕ, h₀≤h → ((minimizers true (2^h-r)).card : ℚ)=P.eval (h : ℚ) := by
  sorry
end DepthMinChallenge
