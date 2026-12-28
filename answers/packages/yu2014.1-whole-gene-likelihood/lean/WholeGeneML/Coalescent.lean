module

public import WholeGeneML.Core

set_option autoImplicit false

@[expose] public section

namespace WholeGeneML
noncomputable section
open Finset
open scoped Classical

inductive Tree (n : ℕ) where
  | leaf (i : Fin n)
  | fork (L R : Tree n)

abbrev Forest (n : ℕ) := List (Tree n)
abbrev Topology (n : ℕ) := Finset (Finset (Fin n))

variable {n : ℕ} {P : Type}

def Tree.cluster : Tree n → Finset (Fin n)
  | .leaf i => {i}
  | .fork a b => a.cluster ∪ b.cluster

def Tree.clades : Tree n → Topology n
  | .leaf i => {{i}}
  | .fork a b => insert (a.cluster ∪ b.cluster) (a.clades ∪ b.clades)

def terminal (T : Topology n) : Forest n → ℕ
  | [a] => if a.clades = T then 1 else 0
  | _ => 0

def joinFirst (a : Tree n) : Forest n → List (Forest n)
  | [] => []
  | b :: F => (Tree.fork a b :: F) :: (joinFirst a F).map (b :: ·)

def mergers : Forest n → List (Forest n)
  | [] => []
  | a :: F => joinFirst a F ++ (mergers F).map (a :: ·)

def rate (F : Forest n) := F.length.choose 2

def finiteEdge (V : Forest n → ℝ) : ℕ → Forest n → ℝ → ℝ
  | 0, F, t => Real.exp (-(rate F:ℝ)*t) * V F
  | k+1, F, t => Real.exp (-(rate F:ℝ)*t) * V F +
    ∫ u in (0:ℝ)..t, Real.exp (-(rate F:ℝ)*u) *
      ((mergers F).map fun G => finiteEdge V k G (t-u)).sum

def ancestral (T : Topology n) : ℕ → Forest n → ℝ
  | 0, F => terminal T F
  | k+1, F => if rate F = 0 then terminal T F else
    ∫ u : ℝ in Set.Ioi 0, Real.exp (-(rate F:ℝ)*u) *
      ((mergers F).map fun G => ancestral T k G).sum

def curve (B : Forest n → Circuit P) : ℕ → Forest n → Curve P
  | 0, F, j => if j = rate F then B F else .num 0
  | k+1, F, j => if j = rate F then B F else
    .div (addAll ((mergers F).map fun G =>
      liftMany (rate F-1-rate G) (rate G) (curve B k G) j)) (rate F)

def root (T : Topology n) : ℕ → Forest n → Circuit P
  | 0, F => .num (terminal T F)
  | k+1, F => if rate F = 0 then .num (terminal T F) else
    .div (addAll ((mergers F).map fun G => root T k G)) (rate F)

end
end WholeGeneML
