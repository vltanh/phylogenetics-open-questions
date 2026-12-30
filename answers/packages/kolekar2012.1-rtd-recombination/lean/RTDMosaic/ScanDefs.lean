module

public import RTDMosaic.Defs
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Finset.Prod

@[expose] public section

noncomputable section
open Finset

namespace RTDMosaic

/-- A word contributes its mean and population variance of greedy gaps. -/
def feature (s w : DNA) : ℝ × ℝ :=
  let m := moments (literalReturns s w)
  (mean m, variance m)

def component (s t w : DNA) : ℝ :=
  ((feature s w).1 - (feature t w).1)^2 + ((feature s w).2 - (feature t w).2)^2

def discrepancy (panel : Finset DNA) (s t : DNA) : ℝ :=
  ∑ w ∈ panel, component s t w

/-- Squared feature distance after transforming the variance coordinate. -/
def transformed (g : ℝ → ℝ) (panel : Finset DNA) (s t : DNA) : ℝ :=
  ∑ w ∈ panel, (((feature s w).1 - (feature t w).1)^2 +
    (g (feature s w).2 - g (feature t w).2)^2)

variable {A : Type*}

/-- A template for each source label. Only the order of query windows matters. -/
def localLoss (panel : Finset DNA) (query : ℕ → DNA) (ref : A → DNA) (i : ℕ) (a : A) : ℝ :=
  discrepancy panel (query i) (ref a)

def dataCost (c : ℕ → A → ℝ) (n : ℕ) (z : ℕ → A) : ℝ :=
  ∑ i ∈ range (n+1), c i (z i)

/-- Positions run from zero to n. A switch is indexed by its right position. -/
def switches [DecidableEq A] (n : ℕ) (z : ℕ → A) : Finset ℕ :=
  (Icc 1 n).filter fun i => z (i-1) ≠ z i

def mismatches [DecidableEq A] (n : ℕ) (z y : ℕ → A) : Finset ℕ :=
  (range (n+1)).filter fun i => z i ≠ y i

def objective [DecidableEq A] (c : ℕ → A → ℝ) (τ : ℝ) (n : ℕ) (z : ℕ → A) : ℝ :=
  dataCost c n z + τ * (switches n z).card

def best [Fintype A] [Nonempty A] (f : A → ℝ) : ℝ :=
  univ.inf' univ_nonempty f

/-- Minimum penalized cost ending at each label. -/
def bellman [Fintype A] [Nonempty A] (c : ℕ → A → ℝ) (τ : ℝ) : ℕ → A → ℝ
  | 0 => c 0
  | n+1 => fun a => c (n+1) a + min (bellman c τ n a) (τ + best (bellman c τ n))

def gain [Fintype A] [Nonempty A] (c : ℕ → A → ℝ) (τ : ℝ) (n : ℕ) : ℝ :=
  best (fun a => dataCost c n (fun _ => a)) - best (bellman c τ n)

/-- Total possible erosion of a per-window advantage γ for the true label. -/
def Advantage (c : ℕ → A → ℝ) (n : ℕ) (z : ℕ → A) (γ B : ℝ) : Prop :=
  ∃ δ : ℕ → ℝ, (∀ i ≤ n, 0 ≤ δ i) ∧ (∑ i ∈ range (n+1), δ i) ≤ B ∧
    ∀ i ≤ n, ∀ a, z i ≠ a → c i (z i) + γ ≤ c i a + δ i

/-- All segments adjacent to a jump have length at least r. -/
def LongRuns [DecidableEq A] (n r : ℕ) (z : ℕ → A) : Prop :=
  (∀ b ∈ switches n z, r ≤ b ∧ b+r ≤ n+1) ∧
  ∀ b ∈ switches n z, ∀ d ∈ switches n z, b < d → b+r ≤ d

/-- Order and flanking labels agree. Total displacement is at most d. -/
def Aligned [DecidableEq A] (n : ℕ) (z y : ℕ → A) (d : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, StrictMonoOn f (↑(switches n z) : Set ℕ) ∧
    (switches n z).image f = switches n y ∧
    (∀ b ∈ switches n z, y (f b - 1) = z (b-1) ∧ y (f b) = z b) ∧
    ∑ b ∈ switches n z, (b - f b + (f b - b)) ≤ d

/-- A full neighbourhood on both sides of every jump and disjoint neighbourhoods. -/
def Spaced [DecidableEq A] (n r : ℕ) (z : ℕ → A) : Prop :=
  (∀ b ∈ switches n z, r ≤ b ∧ b+r ≤ n+1) ∧
  ∀ b ∈ switches n z, ∀ d ∈ switches n z, b < d → b+2*r ≤ d

def near (r b d : ℕ) : Prop := b < d+r ∧ d < b+r

def upperRank {I : Type*} [Fintype I] (s : I → ℝ) (i : I) : ℕ :=
  (univ.filter fun j => s i ≤ s j).card

def meanScore {Ω : Type*} [Fintype Ω] (p f : Ω → ℝ) : ℝ :=
  ∑ ω, p ω * f ω

/-- The joint distribution of sequence scores is invariant under permutation. -/
def Exchangeable {I Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (s : Ω → I → ℝ) : Prop :=
  ∀ (π : Equiv.Perm I) (f : (I → ℝ) → ℝ),
    meanScore p (fun ω => f (s ω ∘ π)) = meanScore p (fun ω => f (s ω))

def blockU (K : ℕ) : DNA := [Base.C] ++ List.replicate K Base.A ++ [Base.C]
def blockV (K : ℕ) : DNA := [Base.C] ++ List.replicate (K+1) Base.A

def testWindows (K : ℕ) (s : DNA) (i : ℕ) : DNA :=
  window s (if i = 0 then 3*K-1 else 7*K) (K+2)

def testRefs (K : ℕ) (b : Bool) : DNA := if b then blockV K else blockU K

def testGain (K : ℕ) (panel : Finset DNA) (τ : ℝ) (s : DNA) : ℝ :=
  gain (localLoss panel (testWindows K s) (testRefs K)) τ 1

end RTDMosaic
