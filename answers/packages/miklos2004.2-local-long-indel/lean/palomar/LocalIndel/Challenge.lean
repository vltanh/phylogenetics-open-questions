import Mathlib

open scoped BigOperators
open Classical

noncomputable section

namespace LocalIndel

abbrev Grid := ℕ → ℕ → ℝ
abbrev Cell (m n : ℕ) := Fin (m+1) × Fin (n+1)

def convolution (a b : Grid) : Grid := fun i j =>
  ∑ u ∈ Finset.range (i+1), ∑ v ∈ Finset.range (j+1), a u v * b (i-u) (j-v)

def reflect (m n : ℕ) (a : Grid) : Grid := fun i j => a (m-i) (n-j)

def dot (m n : ℕ) (a b : Grid) : ℝ :=
  ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (n+1), a i j * b i j

structure Tables where
  leading : Grid
  internal : Grid
  trailing : Grid
  unmatched : Grid

def chunkKernels (t : Tables) (γ : ℝ) : Tables :=
  ⟨(fun i j => if i = 0 ∨ j = 0 then 0 else γ^i * t.leading (i-1) (j-1)),
   (fun i j => if i = 0 ∨ j = 0 then 0 else γ^i * t.internal (i-1) (j-1)),
   (fun i j => γ^i * t.trailing i j),
   (fun i j => γ^i * t.unmatched i j)⟩

def fill (start inner d : Grid) : ℕ → Grid
  | 0 => fun _ _ => 0
  | k+1 => fun i j => d i j * (start i j + convolution (fill start inner d k) inner i j)

def forward (m : ℕ) (K : Tables) (s d : Grid) : Grid :=
  fill (convolution s K.leading) K.internal d (m+1)

def backward (m n : ℕ) (K : Tables) (t d : Grid) : Grid :=
  fill (convolution t K.trailing) K.internal (reflect m n d) (m+1)

def dividedTotal (m n : ℕ) (K : Tables) (s t d : Grid) : ℝ :=
  dot m n (forward m K s d) (reflect m n (convolution t K.trailing)) +
    dot m n (convolution s K.unmatched) (reflect m n t)

def weakAfter {m n : ℕ} (a b : Cell m n) : Prop := a.1 ≤ b.1 ∧ a.2 ≤ b.2

def strictAfter {m n : ℕ} (a b : Cell m n) : Prop := a.1 < b.1 ∧ a.2 < b.2

def delta {m n : ℕ} (a b : Cell m n) (f : Grid) : ℝ :=
  f (b.1.val-a.1.val) (b.2.val-a.2.val)

def atCell {m n : ℕ} (f : Grid) (a : Cell m n) : ℝ := f a.1.val a.2.val

def matchSuffix {m n : ℕ} (K : Tables) (d : Grid) (ending : Cell m n) :
    Cell m n → List (Cell m n) → ℝ
  | curr, [] => if weakAfter curr ending then delta curr ending K.trailing else 0
  | curr, nxt :: rest =>
    if strictAfter curr nxt then
      delta curr nxt K.internal * atCell d nxt * matchSuffix K d ending nxt rest
    else 0

def alignmentWeight {m n : ℕ} (K : Tables) (s t d : Grid)
    (start ending : Cell m n) (seq : List (Cell m n)) : ℝ :=
  let outside := atCell s start * t (m-ending.1.val) (n-ending.2.val)
  outside * match seq with
    | [] => if weakAfter start ending then delta start ending K.unmatched else 0
    | first :: tail =>
        if strictAfter start first then
          delta start first K.leading * atCell d first * matchSuffix K d ending first tail
        else 0

def sumRoutes (m n : ℕ) (f : Cell m n → Cell m n → List (Cell m n) → ℝ) : ℝ :=
  ∑ start : Cell m n, ∑ ending : Cell m n,
    ∑ k : Fin (min m n+1), ∑ seq : Fin k.val → Cell m n, f start ending (List.ofFn seq)

def allMass (m n : ℕ) (K : Tables) (s t d : Grid) : ℝ :=
  sumRoutes m n (alignmentWeight K s t d)

def matchMass (m n : ℕ) (K : Tables) (s t d : Grid) (p : Cell m n) : ℝ :=
  sumRoutes m n (fun a b f => if p ∈ f then alignmentWeight K s t d a b f else 0)

noncomputable def beginMass (m n : ℕ) (K : Tables) (s t d : Grid)
    (p : Cell m n) : ℝ :=
  sumRoutes m n (fun a b f => if a = p then alignmentWeight K s t d a b f else 0)

noncomputable def endMass (m n : ℕ) (K : Tables) (s t d : Grid)
    (p : Cell m n) : ℝ :=
  sumRoutes m n (fun a b f => if b = p then alignmentWeight K s t d a b f else 0)

def Causal (K : Tables) : Prop :=
  (∀ i, K.leading i 0 = 0 ∧ K.leading 0 i = 0) ∧
  (∀ i, K.internal i 0 = 0 ∧ K.internal 0 i = 0)

noncomputable def variationalBound {ι : Type*} [Fintype ι]
    (lower actual : ι → ℝ) : ℝ :=
  (∑ z, |actual z / (∑ i, actual i) - lower z / (∑ i, lower i)|) / 2

theorem dividedTotal_eq_sumRoutes
    (m n : ℕ) (K : Tables) (hK : Causal K) (s t d : Grid) :
    dividedTotal m n K s t d = allMass m n K s t d := by
  sorry

theorem match_marginal_mass
    (m n : ℕ) (K : Tables) (hK : Causal K) (s t d : Grid) (p : Cell m n) :
    matchMass m n K s t d p =
      atCell (forward m K s d) p *
        (convolution t K.trailing (m-p.1.val) (n-p.2.val) +
         convolution (backward m n K t d) K.internal (m-p.1.val) (n-p.2.val)) := by
  sorry

theorem endpoint_marginal_masses
    (m n : ℕ) (K : Tables) (hK : Causal K) (s t d : Grid) (p : Cell m n) :
    beginMass m n K s t d p = atCell s p *
      (convolution (backward m n K t d) K.leading (m-p.1.val) (n-p.2.val) +
       convolution t K.unmatched (m-p.1.val) (n-p.2.val)) ∧
    endMass m n K s t d p = atCell (reflect m n t) p *
      (atCell (convolution (forward m K s d) K.trailing) p +
       atCell (convolution s K.unmatched) p) := by
  sorry

theorem bracket_variational_bound
    {ι : Type*} [Fintype ι] (lower actual upper : ι → ℝ)
    (h : ∀ i, 0 ≤ lower i ∧ lower i ≤ actual i ∧ actual i ≤ upper i)
    (hpos : 0 < ∑ i, lower i) :
    variationalBound lower actual ≤ 1 - (∑ i, lower i) / (∑ i, upper i) := by
  sorry

end LocalIndel
