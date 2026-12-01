module
public import Mathlib
public noncomputable section

namespace Horton

inductive Tree where
  | leaf
  | fork (l r : Tree)
  deriving DecidableEq

def leaves : Tree → ℕ
  | .leaf => 1
  | .fork l r => leaves l + leaves r
def order : Tree → ℕ
  | .leaf => 1
  | .fork l r => max (order l) (order r) + if order l = order r then 1 else 0
def b (j : ℕ) : Tree → ℕ
  | .leaf => if j=1 then 1 else 0
  | .fork l r => b j l + b j r + if order l=order r ∧ j=order l+1 then 1 else 0
def score (w : ℕ → ℝ) : Tree → ℝ
  | .leaf => 0
  | .fork l r => score w l + score w r + if order l=order r then w (order l+1) else 0
def Comb : Tree → Prop
  | .leaf => True
  | .fork l r => (l=.leaf ∧ Comb r) ∨ (r=.leaf ∧ Comb l)
def perfect : ℕ → Tree
  | 0 => .leaf
  | h+1 => .fork (perfect h) (perfect h)
def comb : ℕ → Tree
  | 0 => .leaf
  | 1 => .leaf
  | n+2 => .fork .leaf (comb (n+1))
def Balance (f : Tree → ℝ) :=
  (∀ t, f (comb (leaves t)) ≤ f t ∧ (f (comb (leaves t))=f t ↔ Comb t)) ∧
  (∀ h t, leaves t=2^h → f t ≤ f (perfect h) ∧ (f t=f (perfect h) ↔ t=perfect h))

def cap (w : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, w (i+2) * (n/2^(i+1) : ℕ)
def optimal (w : ℕ → ℝ) (maximize : Bool) : ℕ → ℕ → ℕ → ℝ
  | 0, j,s => if j=1 then 0 else w j*s
  | k+1,j,s =>
    let scores := (List.range (s/2)).map fun m => optimal w maximize k (j+1) (m+1)
    (if j=1 then 0 else w j*s) +
      (if maximize then scores.max?.getD 0 else scores.min?.getD 0)

-- Unordered canonical code used solely to weight a plane embedding by its multiplicity.
def code : Tree → ℕ
  | .leaf => 0
  | .fork l r => Nat.pair (min (code l) (code r)) (max (code l) (code r))+1
def orientations : Tree → ℕ
  | .leaf => 1
  | .fork l r => (if code l=code r then 1 else 2)*orientations l*orientations r
def yule : Tree → ℝ
  | .leaf => 1
  | .fork l r => yule l * yule r / ((leaves l+leaves r-1 : ℕ):ℝ)
inductive Model where | plane | unordered | yule deriving DecidableEq
def wt (m : Model) (t : Tree) : ℝ :=
  match m with
  | .plane => 1
  | .unordered => 1/(orientations t : ℝ)
  | .yule => Horton.yule t

def pool : ℕ → Finset Tree
  | 0 => {.leaf}
  | d+1 => insert .leaf (((pool d).product (pool d)).image fun p => Tree.fork p.1 p.2)
def moment (m : Model) (w : ℕ → ℝ) (j n k : ℕ) : ℝ :=
  ∑ t ∈ (pool n).filter (fun t => leaves t=n ∧ order t=j), wt m t * (score w t)^k

def jetProd (f g : ℕ → ℝ) (k : ℕ) : ℝ := ∑ a ∈ Finset.range (k+1),
  (k.choose a : ℝ)*f a*g (k-a)
def sizeProd (f g : ℕ → ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n-1), jetProd (f (i+1)) (g (n-i-1)) k

def step (m : Model) (w : ℕ → ℝ) (j n k : ℕ) : ℝ :=
  let prev := moment m w (j-1)
  let lower := fun i r => ∑ a ∈ Finset.range j, moment m w a i r
  let pair := fun r => sizeProd prev prev n r
  let diag := fun r => if n%2=0 then (2:ℝ)^r * prev (n/2) r else 0
  let birth := fun r => if m=.unordered then (pair r+diag r)/2 else pair r
  let mixed := sizeProd lower (moment m w j) n k
  let result := jetProd (fun a => (w j)^a) birth k + (if m=.unordered then 1 else 2)*mixed
  if m=.yule then result / (n-1 : ℕ) else result

end Horton
