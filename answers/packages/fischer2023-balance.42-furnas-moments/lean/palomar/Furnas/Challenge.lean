module
/- The plane history representation comes from the width-increase package
at 69ca9b02c30a9b7a2593288020e178e18f3c72f2 (Apache-2.0). -/
public import Mathlib

public noncomputable section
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
    if i<j then offset n i + (x-1)*W j + y
    else if j<i then offset n j + (y-1)*W i + x
    else offset n i + (a-1)*W i - a*(a-1)/2 + max x y

def cat (i : ℕ) : ℝ := (((2*i).choose i : ℕ) : ℝ)/(i+1)
def p (M : Model) (i a : ℕ) : ℝ := average M i (fun t => if t.rank=a then 1 else 0)
def split (M : Model) (n i : ℕ) : ℝ :=
  (if 2*i=n then 1 else 2) * (match M with
  | .yule => (1 : ℝ)/(n-1 : ℕ)
  | .uniform => cat (i-1)*cat (n-i-1)/cat (n-1))
def m (M : Model) (n k : ℕ) : ℝ := average M n (fun t => (t.rank : ℝ)^k)
def pre (M : Model) (n a d : ℕ) : ℝ :=
  ∑ b ∈ Finset.Ioc a (W n), (b : ℝ)^d*p M n b
def block (M : Model) (n i k : ℕ) : ℝ :=
  let j := n-i
  let off : ℝ := offset n i
  if i<j then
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
end Furnas

namespace FurnasChallenge
open Furnas Filter Topology
open scoped BigOperators

theorem finiteMoments (M : Model) (n k : ℕ) (hn : 2≤n) (hk : k=1 ∨ k=2) : m M n k = ∑ i ∈ Finset.Icc 1 (n/2), split M n i*block M n i k := by
  sorry

theorem singleton (M : Model) : m M 1 1=1 ∧ m M 1 2=1 := by
  sorry

theorem enumerationConstants : ∃ ρ c : ℝ, Constants ρ c := by
  sorry

theorem yuleCDF (ρ c : ℝ) (hc : Constants ρ c) (x : ℝ) : Tendsto (fun n => dcdf n x) atTop (𝓝 (if x<0 then 0 else x/Real.sqrt (x^2+16*c^2))) := by
  sorry

theorem yuleMean (ρ c : ℝ) (hc : Constants ρ c) : Tendsto (fun n : ℕ => Real.sqrt n*(1-fmean .yule n)) atTop (𝓝 (4*c)) := by
  sorry

theorem yuleVariance (ρ c : ℝ) (hc : Constants ρ c) : Tendsto (fun n : ℕ => n*fvar .yule n/Real.log n) atTop (𝓝 (8*c^2)) := by
  sorry

theorem pdaLimit (ρ c : ℝ) (hc : Constants ρ c) : ∃! μ : Measure ℝ, fixed ρ μ := by
  sorry

theorem pdaConvergence (ρ c : ℝ) (hc : Constants ρ c) (μ : Measure ℝ) (hμ : fixed ρ μ) (f : ℝ → ℝ) (hf : Continuous f) : Tendsto (fun n => average .uniform n (fun t => f (fractional t))) atTop (𝓝 (∫ x, f x ∂μ)) := by
  sorry

theorem pdaType (ρ c : ℝ) (hc : Constants ρ c) (μ : Measure ℝ) (hμ : fixed ρ μ) : (∀ x : ℝ, μ {x}=0) ∧ (∀ a b : ℝ, 0≤a → a<b → b≤1 → 0<μ (Set.Ioo a b)) ∧ ∃ E : Set ℝ, MeasurableSet E ∧ volume E=0 ∧ μ E=1 := by
  sorry

theorem pdaMoments (ρ c : ℝ) (hc : Constants ρ c) : 0<center ρ ∧ 0<spread ρ ∧ Tendsto (fmean .uniform) atTop (𝓝 (center ρ)) ∧ Tendsto (fvar .uniform) atTop (𝓝 (spread ρ)) := by
  sorry
end FurnasChallenge
