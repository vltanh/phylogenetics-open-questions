module
public import Mathlib
@[expose] public noncomputable section
namespace TreeChoice
open Finset
open scoped Classical

def fork {X : Type} (d : X → X → ℝ) (o x y : X) :=
  (d o x + d o y - d x y) / 2

structure Paths (X P : Type) (d : X → X → ℝ) (o : X) where
  point : X → ℝ → P
  len : P → P → ℝ
  common : X → X → ℝ
  bounded : ∀ x y, 0 ≤ common x y ∧ common x y ≤ min (d o x) (d o y)
  join : ∀ x y, d x y = d o x + d o y - 2 * common x y
  apart : ∀ a b, len a b = 0 ↔ a = b
  all : ∀ a, ∃ x, ∃ t ∈ Set.Icc 0 (d o x), point x t = a
  arc : ∀ x y, ∀ t ∈ Set.Icc 0 (d o x), ∀ u ∈ Set.Icc 0 (d o y),
    len (point x t) (point y u) = t + u - 2 * min (min t u) (common x y)

def editRow (a : ℕ) : List ℕ → List ℕ → ℕ → List ℕ
  | b :: bs, p :: q :: ds, left =>
    let e := min (p + if a = b then 0 else 1) (min (q+1) (left+1))
    e :: editRow a bs (q :: ds) e
  | _, _, _ => []

def edit (x y : List ℕ) : ℕ :=
  let row := x.foldl (fun ps a =>
    let start := ps.headD 0 + 1
    start :: editRow a y ps start) (List.range (y.length+1))
  row.getLastD 0

def w1 : List ℕ := [0,1,0,0,0,2]
def w2 : List ℕ := [0,1,2,2,0,2]
def w3 : List ℕ := [3,0,0,2,2,2]
def w4 : List ℕ := [3,0,0,2,0,1]

def genuine {W : Type} (d : W → W → ℝ) :=
  (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z)

def distances {W L : Type} (d : W → W → ℝ) (x : L → W) (i j : L) := d (x i) (x j)

def refines {X Y Z : Type} (f : X → Y) (g : X → Z) :=
  ∀ x y, f x = f y → g x = g y

def coded {W : Type} (base : W → W → ℕ) (k : Sym2 W → ℕ) (δ : ℝ) (x y : W) :=
  if x = y then 0 else (base x y : ℝ) + δ * (1 - 1 / ((k s(x,y) : ℝ) + 2))

def score {X A : Type} [Fintype X] (w : X → A → ℝ) (r : X → A) :=
  ∑ x, w x (r x)

def cell {X A Y : Type} [Fintype X] (w : X → A → ℝ) (f : X → Y) (y : Y) (a : A) :=
  ∑ x, if f x = y then w x a else 0

def best {Y A : Type} (w : Y → A → ℝ) (r : Y → A) :=
  ∀ y a, w y a ≤ w y (r y)

end TreeChoice
