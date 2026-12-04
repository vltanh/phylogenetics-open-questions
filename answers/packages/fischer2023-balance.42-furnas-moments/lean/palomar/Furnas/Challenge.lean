module
/- The plane history representation comes from the width-increase package
at 69ca9b02c30a9b7a2593288020e178e18f3c72f2 (Apache-2.0). -/
public import Mathlib

@[expose] public noncomputable section
namespace Furnas
open scoped BigOperators
inductive Model where | uniform | yule
deriving DecidableEq

inductive Tree where | leaf | fork (left right : Tree)
deriving DecidableEq

def Tree.size : Tree → ℕ
  | .leaf => 1
  | .fork l r => l.size+r.size

def allTrees : ℕ → Finset Tree
  | 0 => ∅
  | 1 => {.leaf}
  | n+2 => Finset.univ.biUnion fun i : Fin (n+1) =>
      ((allTrees (i.val+1)).product (allTrees (n+1-i.val))).image
        (fun p => Tree.fork p.1 p.2)
termination_by n => n
decreasing_by all_goals omega

def branchWeight (M : Model) (s i : ℕ) : ℕ :=
  match M with
  | .uniform => 1
  | .yule => Nat.choose (s-2) (i-1)

def Tree.weight (M : Model) : Tree → ℕ
  | .leaf => 1
  | .fork l r => branchWeight M (l.size+r.size) l.size * l.weight M * r.weight M

def total (M : Model) (n : ℕ) : ℕ := ∑ t ∈ allTrees n, t.weight M
def average (M : Model) (n : ℕ) (f : Tree → ℝ) : ℝ :=
  (∑ t ∈ allTrees n, (t.weight M : ℝ) * f t) / total M n
def Tree.key : Tree → String
  | .leaf => "x"
  | .fork l r => let x := l.key; let y := r.key
                 "(" ++ min x y ++ max x y ++ ")"
def W (n : ℕ) := ((allTrees n).image Tree.key).card
def offset (n i : ℕ) := ∑ j ∈ Finset.Ico 1 i, W j * W (n-j)
def Tree.rank : Tree → ℕ
  | .leaf => 1
  | .fork l r =>
    let i := l.size
    let j := r.size
    let x := l.rank
    let y := r.rank
    let a := min x y
    let n := i+j
    if i < j then offset n i + (x-1)*W j + y
    else if j < i then offset n j + (y-1)*W i + x
    else offset n i + (a-1)*W i - a*(a-1)/2 + max x y

def cat (i : ℕ) : ℝ := (((2*i).choose i : ℕ) : ℝ)/(i+1)
def p (M : Model) (i a : ℕ) : ℝ := average M i (fun t => if t.rank=a then 1 else 0)
def prob (M : Model) (n i : ℕ) : ℝ :=
  match M with
  | .yule => (1 : ℝ)/(n-1 : ℕ)
  | .uniform => cat (i-1)*cat (n-i-1)/cat (n-1)

def split (M : Model) (n i : ℕ) : ℝ :=
  (if 2*i=n then 1 else 2) * prob M n i
def m (M : Model) (n k : ℕ) : ℝ := average M n (fun t => (t.rank : ℝ)^k)
def pre (M : Model) (n a d : ℕ) : ℝ :=
  ∑ b ∈ Finset.Ioc a (W n), (b : ℝ)^d*p M n b
def block (M : Model) (n i k : ℕ) : ℝ :=
  let j := n-i
  let off : ℝ := offset n i
  if i < j then
    ∑ a ∈ Finset.range (k+1), ∑ b ∈ Finset.range (k-a+1),
      (k.choose a : ℝ)*((k-a).choose b : ℝ)*(off-W j)^(k-a-b)*(W j : ℝ)^a*m M i a*m M j b
  else ∑ a ∈ Finset.Icc 1 (W i),
    let h : ℝ := off+(a-1 : ℕ)*W i-(a : ℝ)*(a-1 : ℕ)/2
    (p M i a)^2*(h+a)^k+2*p M i a*∑ d ∈ Finset.range (k+1),
      (k.choose d : ℝ)*h^(k-d)*pre M i a d

def fractional (t : Tree) : ℝ := (t.rank : ℝ)/W t.size
def fmean (M : Model) (n : ℕ) := average M n fractional
def fvar (M : Model) (n : ℕ) := average M n (fun t => (fractional t-fmean M n)^2)
def dcdf (n : ℕ) (x : ℝ) : ℝ := by
  classical
  exact average .yule n (fun t => if Real.sqrt n*(1-fractional t) ≤ x then 1 else 0)
open Filter Topology MeasureTheory
def Constants (ρ c : ℝ) : Prop :=
  0<ρ ∧ ρ<1/2 ∧ 0<c ∧ (∑' i : ℕ, (W i : ℝ)*ρ^i)=1 ∧
    Tendsto (fun n : ℕ => (W n : ℝ)*ρ^n*Real.rpow n (3/2 : ℝ)) atTop (𝓝 c)
def q (i : ℕ) : ℝ := if i=0 then 0 else 2*cat (i-1)/4^i
def L (ρ : ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.Ico 1 i, (W j : ℝ)*ρ^j
def U (ρ : ℝ) (i k : ℕ) : ℝ := L ρ i+ρ^i*(k-1 : ℕ)
def symbols (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑' i : ℕ, q i * ∑ k ∈ Finset.Icc 1 (W i), p .uniform i k * f i k
def fixed (ρ : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Set.Icc 0 1)=1 ∧ ∀ f : ℝ → ℝ, Continuous f →
    (∫ x, f x ∂μ)=symbols (fun i k => ∫ x, f (U ρ i k+ρ^i*x) ∂μ)
def center (ρ : ℝ) : ℝ := symbols (U ρ)/(1-symbols (fun i _ => ρ^i))
def spread (ρ : ℝ) : ℝ :=
  symbols (fun i k => (U ρ i k+ρ^i*center ρ-center ρ)^2)/(1-symbols (fun i _ => ρ^(2*i)))
def mass (M : Model) (n : ℕ) (u : Tree) : ℝ :=
  (u.weight M : ℝ) / total M n

end Furnas

namespace FurnasChallenge
open Furnas
open scoped BigOperators

theorem cat_eq (n : ℕ) : cat n = (catalan n : ℝ) := by
  sorry

theorem root_probability (M : Model) (n : ℕ) (i : Fin (n+1)) :
    prob M (n+2) (i.val+1) =
      (branchWeight M (n+2) (i.val+1) : ℝ) * total M (i.val+1) *
        total M (n+1-i.val) / total M (n+2) := by
  sorry

theorem singleton (M : Model) : m M 1 1 = 1 ∧ m M 1 2 = 1 := by
  sorry

theorem rank_unequal_real (l r : Tree) (h : l.size < r.size) :
    ((l.fork r).rank : ℝ) = (offset (l.size + r.size) l.size : ℝ) - (W r.size : ℝ) +
      (W r.size : ℝ) * (l.rank : ℝ) + (r.rank : ℝ) := by
  sorry

theorem fractional_unequal (l r : Tree) (h : l.size < r.size) :
    fractional (l.fork r) = (offset (l.size + r.size) l.size : ℝ) / W (l.size + r.size) +
      (W r.size : ℝ) / W (l.size + r.size) * ((l.rank : ℝ) - 1 + fractional r) := by
  sorry

theorem split_rank_moment (M : Model) (n k : ℕ) (hn : 2 ≤ n) :
    m M n k = ∑ i ∈ Finset.Icc 1 (n/2),
      split M n i * average M i (fun l => average M (n-i) (fun r => ((l.fork r).rank : ℝ)^k)) := by
  sorry

theorem rank_equal_real (l r : Tree) (he : l.size = r.size) (hW : l.rank ≤ W l.size) :
    let a := min l.rank r.rank
    ((l.fork r).rank : ℝ) = (offset (l.size + r.size) l.size : ℝ) +
      (↑(a-1) : ℝ) * W l.size - (a : ℝ) * (↑(a-1) : ℝ) / 2 + max (l.rank : ℝ) (r.rank : ℝ) := by
  sorry

theorem equal_block_moment (M : Model) (i k : ℕ)
    (h : ∀ t ∈ allTrees i, t.rank ∈ Finset.Icc 1 (W i)) :
    average M i (fun l => average M i (fun r => ((l.fork r).rank : ℝ)^k)) = block M (2*i) i k := by
  sorry

theorem unequal_block_moment (M : Model) (n i k : ℕ)
    (hi : 0 < i) (hlt : i < n-i) (hk : k = 1 ∨ k = 2) :
    average M i (fun l => average M (n-i) (fun r => ((l.fork r).rank : ℝ)^k)) =
      block M n i k := by
  sorry

theorem finite_moments_of_rank_support (M : Model) (n k : ℕ)
    (hn : 2 ≤ n) (hk : k = 1 ∨ k = 2)
    (support : ∀ i, 2*i = n → ∀ t ∈ allTrees i, t.rank ∈ Finset.Icc 1 (W i)) :
    m M n k = ∑ i ∈ Finset.Icc 1 (n/2), split M n i * block M n i k := by
  sorry

theorem yule_deficit_threshold (c v x : ℝ)
    (hc : 0 < c) (hv : 0 ≤ v) (hv1 : v < 1) (hx : 0 ≤ x) :
    4*c*v / Real.sqrt (1-v^2) ≤ x ↔ v ≤ x / Real.sqrt (x^2+16*c^2) := by
  sorry

theorem first_cylinder_discrepancy (ρ c : ℝ) (hc : Constants ρ c) :
    U ρ 1 1 = 0 ∧ q 1 = 1/2 ∧ ρ < q 1 := by
  sorry

end FurnasChallenge
