import Mathlib

/-! Unit-cost global alignment, represented by its ordinary monotone grid path.
The three rows are uniform stretches of `n` base letters. In pair mode the third
coordinate ends at zero and contributes no cost. -/
namespace TriplePrediction

structure Point where
  x : ℕ
  y : ℕ
  z : ℕ
  deriving DecidableEq, Repr

structure Mask where
  x : Bool
  y : Bool
  z : Bool
  deriving DecidableEq, Fintype, Repr

structure Cell (n : ℕ) where
  x : Fin n
  y : Fin n
  z : Fin n
  deriving DecidableEq, Fintype

inductive Order where
  | xyz | xzy | yxz | yzx | zxy | zyx
  deriving DecidableEq, Fintype

inductive Mode where
  | pair | triple
  deriving DecidableEq

structure Words where
  x : ℕ → Bool
  y : ℕ → Bool
  z : ℕ → Bool

def zero : Point := ⟨0, 0, 0⟩
def one : Point := ⟨1, 1, 1⟩
def δ (b : Bool) : ℕ := if b then 1 else 0
def maskPoint (m : Mask) : Point := ⟨δ m.x, δ m.y, δ m.z⟩
def nonempty (m : Mask) : Prop := m.x = true ∨ m.y = true ∨ m.z = true

def plus (p q : Point) : Point := ⟨p.x + q.x, p.y + q.y, p.z + q.z⟩
def scale (t : ℕ) (p : Point) : Point := ⟨t * p.x, t * p.y, t * p.z⟩
def advance (p : Point) (m : Mask) : Point := plus p (maskPoint m)
def walk (p : Point) (m : Mask) (r : ℕ) : Point := plus p (scale r (maskPoint m))
def full (n t : ℕ) : Point := ⟨n*t, n*t, n*t⟩
def pairEnd (n t : ℕ) : Point := ⟨n*t, n*t, 0⟩
def within (n t : ℕ) (p : Point) : Prop :=
  p.x ≤ n*t ∧ p.y ≤ n*t ∧ p.z ≤ n*t

instance (m : Mask) : Decidable (nonempty m) := by
  unfold nonempty
  infer_instance

instance (n t : ℕ) (p : Point) : Decidable (within n t p) := by
  unfold within
  infer_instance

def Cell.point {n : ℕ} (c : Cell n) : Point := ⟨c.x, c.y, c.z⟩

def permute : Order → Point → Point
  | .xyz, p => p
  | .xzy, p => ⟨p.x,p.z,p.y⟩
  | .yxz, p => ⟨p.y,p.x,p.z⟩
  | .yzx, p => ⟨p.y,p.z,p.x⟩
  | .zxy, p => ⟨p.z,p.x,p.y⟩
  | .zyx, p => ⟨p.z,p.y,p.x⟩

def inverse : Order → Order
  | .xyz => .xyz | .xzy => .xzy | .yxz => .yxz
  | .yzx => .zxy | .zxy => .yzx | .zyx => .zyx

def sorted (o : Order) (r : Point) : Prop :=
  (permute o r).z ≤ (permute o r).y ∧
    (permute o r).y ≤ (permute o r).x

def letter (f : ℕ → Bool) (p : ℕ) (b : Bool) : Option Bool :=
  if b then some (f p) else none

def mismatch (a b : Option Bool) : ℤ := if a = b then 0 else 1

def columnCost (mode : Mode) (w : Words) (p : Point) (m : Mask) : ℤ :=
  let a := letter w.x p.x m.x
  let b := letter w.y p.y m.y
  let c := letter w.z p.z m.z
  mismatch a b + (if mode = .triple then mismatch a c + mismatch b c else 0)

def blockIndex (t : ℕ) (p : Point) : Point := ⟨p.x/t,p.y/t,p.z/t⟩
def stepCost (mode : Mode) (w : Words) (t : ℕ) (p : Point) (m : Mask) : ℤ :=
  columnCost mode w (blockIndex t p) m

inductive Trace (n t : ℕ) (mode : Mode) (w : Words) : Point → Point → ℤ → Prop
  | nil (p : Point) : Trace n t mode w p p 0
  | cons (p : Point) (m : Mask) {q : Point} {v : ℤ}
      (hm : nonempty m) (hp : within n t p) (hp' : within n t (advance p m))
      (tail : Trace n t mode w (advance p m) q v) :
      Trace n t mode w p q (stepCost mode w t p m + v)

def HasCost (n t : ℕ) (mode : Mode) (w : Words) (e : Point) (c : ℤ) : Prop :=
  Trace n t mode w zero e c

def Optimum (n t : ℕ) (mode : Mode) (w : Words) (e : Point) (c : ℤ) : Prop :=
  HasCost n t mode w e c ∧ ∀ d, HasCost n t mode w e d → c ≤ d

/-- A global integer-valued potential; no interpolation or division is used. -/
def rounded (n t p r : ℕ) : ℕ :=
  ((Finset.range n).filter (fun j => j*t+r < p)).card

def potential (n t : ℕ) (V : Point → ℤ) (p : Point) : ℤ :=
  ∑ r ∈ Finset.range t, V ⟨rounded n t p.x r,
    rounded n t p.y r, rounded n t p.z r⟩

def affine012 (V : Point → ℤ) (c r : Point) (t : ℕ) : ℤ :=
  let a := V c
  let b := V (plus c ⟨1,0,0⟩)
  let d := V (plus c ⟨1,1,0⟩)
  let e := V (plus c one)
  (t:ℤ)*a + (r.x:ℤ)*(b-a) + (r.y:ℤ)*(d-b) + (r.z:ℤ)*(e-d)

def affine (V : Point → ℤ) (c r : Point) (t : ℕ) (o : Order) : ℤ :=
  affine012 (fun p => V (permute (inverse o) p)) (permute o c) (permute o r) t

def slope (V : Point → ℤ) (c : Point) (o : Order) (m : Mask) : ℤ :=
  affine V c (maskPoint m) 0 o

def Certified (n : ℕ) (mode : Mode) (w : Words) (V : Point → ℤ) : Prop :=
  ∀ c : Cell n, ∀ o : Order, ∀ m : Mask,
    slope V c.point o m ≤ columnCost mode w c.point m

/-- The binary word 0001, with a harmless total extension outside 0,...,3. -/
def wordX (i : ℕ) : Bool := decide (i = 3)
def wordY (i : ℕ) : Bool := decide (i = 1 ∨ i = 2)
def wordGood (i : ℕ) : Bool := decide (i = 0 ∨ i = 2 ∨ i = 3)
def wordBad (i : ℕ) : Bool := decide (i = 0 ∨ i = 1 ∨ i = 3)

def goodWords : Words := ⟨wordX,wordY,wordGood⟩
def badWords : Words := ⟨wordX,wordY,wordBad⟩
def xyWords : Words := ⟨wordX,wordY,fun _ => false⟩
def xgWords : Words := ⟨wordX,wordGood,fun _ => false⟩
def xbWords : Words := ⟨wordX,wordBad,fun _ => false⟩
def ygWords : Words := ⟨wordY,wordGood,fun _ => false⟩
def ybWords : Words := ⟨wordY,wordBad,fun _ => false⟩

/-- All path edit-count summaries, with multiplicity, by the standard three-way recurrence. -/
structure Summary where
  substitutions : ℕ
  deletions : ℕ
  insertions : ℕ
  deriving DecidableEq, Repr

def Summary.cost (s : Summary) : ℕ := s.substitutions+s.deletions+s.insertions

/-- A conventional two-row global alignment, read from left to right.
The constructors record which nonempty subset of the two rows advances. -/
inductive PairHistory : List Bool → List Bool → Type
  | nil : PairHistory [] []
  | delete (a : Bool) {xs ys : List Bool} :
      PairHistory xs ys → PairHistory (a::xs) ys
  | insert (b : Bool) {xs ys : List Bool} :
      PairHistory xs ys → PairHistory xs (b::ys)
  | pair (a b : Bool) {xs ys : List Bool} :
      PairHistory xs ys → PairHistory (a::xs) (b::ys)

def historySummary {xs ys : List Bool} : PairHistory xs ys → Summary
  | .nil => ⟨0,0,0⟩
  | .delete _ h => let s := historySummary h; {s with deletions := s.deletions+1}
  | .insert _ h => let s := historySummary h; {s with insertions := s.insertions+1}
  | .pair a b h => let s := historySummary h
                  {s with substitutions := s.substitutions + if a=b then 0 else 1}

def histories : (xs ys : List Bool) → List (PairHistory xs ys)
  | [], [] => [.nil]
  | a::xs, [] => (histories xs []).map (.delete a)
  | [], b::ys => (histories [] ys).map (.insert b)
  | a::xs, b::ys =>
      (histories xs (b::ys)).map (.delete a) ++
      (histories (a::xs) ys).map (.insert b) ++
      (histories xs ys).map (.pair a b)
termination_by xs ys => xs.length+ys.length
decreasing_by all_goals (simp_wf <;> omega)

def summaries (xs ys : List Bool) : List Summary :=
  (histories xs ys).map historySummary

def minHistoryCost (xs ys : List Bool) : ℕ :=
  ((summaries xs ys).map Summary.cost).foldl min (xs.length+ys.length)

def optimalSummaries (xs ys : List Bool) : Multiset Summary :=
  ↑((summaries xs ys).filter (fun s => s.cost = minHistoryCost xs ys))

def X : List Bool := [false,false,false,true]
def Y : List Bool := [false,true,true,false]
def G : List Bool := [true,false,true,true]
def B : List Bool := [true,true,false,true]

/-- Executable base witnesses, distinct from the lower-bound certificates. -/
def finish : Point → List Mask → Point
  | p, [] => p
  | p, m::ms => finish (advance p m) ms

def score (mode : Mode) (w : Words) : Point → List Mask → ℤ
  | _, [] => 0
  | p, m::ms => columnCost mode w p m + score mode w (advance p m) ms

def safe (n : ℕ) : Point → List Mask → Bool
  | p, [] => decide (within n 1 p)
  | p, m::ms => decide (nonempty m ∧ within n 1 p ∧ within n 1 (advance p m)) &&
      safe n (advance p m) ms


end TriplePrediction

namespace TriplePredictionChallenge
open TriplePrediction

theorem uniform_pair_distances (t : ℕ) (ht : 0<t) :
    Optimum 4 t .pair xyWords (pairEnd 4 t) (3*(t:ℤ)) ∧
    Optimum 4 t .pair xgWords (pairEnd 4 t) (2*(t:ℤ)) ∧
    Optimum 4 t .pair xbWords (pairEnd 4 t) (2*(t:ℤ)) ∧
    Optimum 4 t .pair ygWords (pairEnd 4 t) (2*(t:ℤ)) ∧
    Optimum 4 t .pair ybWords (pairEnd 4 t) (2*(t:ℤ)) := by
  sorry

theorem uniform_triple_costs (t : ℕ) (ht : 0<t) :
    Optimum 4 t .triple goodWords (full 4 t) (7*(t:ℤ)) ∧
    Optimum 4 t .triple badWords (full 4 t) (8*(t:ℤ)) := by
  sorry

theorem certificate_sound (n t : ℕ) (mode : Mode) (w : Words) (V : Point→ℤ)
    (hn : 0<n) (ht : 0<t) (hV : Certified n mode w V)
    {p q : Point} {v : ℤ} (h : Trace n t mode w p q v) :
    potential n t V q - potential n t V p ≤ v := by
  sorry

theorem stretch_witness (n t : ℕ) (mode : Mode) (w : Words)
    (p : Point) (ms : List Mask) (ht : 0<t) (hs : safe n p ms = true) :
    Trace n t mode w (scale t p) (scale t (finish p ms))
      ((t:ℤ)*score mode w p ms) := by
  sorry

theorem rounded_closed (n t c u r : ℕ) (ht : 0<t) (hc : c<n)
    (hu : u≤t) (hr : r<t) :
    rounded n t (c*t+u) r = c + if r<u then 1 else 0 := by
  sorry

theorem potential_cell (n t : ℕ) (V : Point→ℤ) (c r : Point) (o : Order)
    (ht : 0<t) (hc : c.x<n ∧ c.y<n ∧ c.z<n)
    (hr : r.x≤t ∧ r.y≤t ∧ r.z≤t) (hs : sorted o r) :
    potential n t V ⟨c.x*t+r.x,c.y*t+r.y,c.z*t+r.z⟩ = affine V c r t o := by
  sorry

theorem optimal_edit_count_profiles :
    minHistoryCost X Y = 3 ∧ minHistoryCost X G = 2 ∧
    minHistoryCost X B = 2 ∧ minHistoryCost Y G = 2 ∧ minHistoryCost Y B = 2 ∧
    optimalSummaries X Y =
      (⟨3,0,0⟩ ::ₘ Multiset.replicate 5 ⟨1,1,1⟩) ∧
    optimalSummaries X G = {⟨2,0,0⟩} ∧
    optimalSummaries X B = {⟨2,0,0⟩} ∧
    optimalSummaries Y G = {⟨0,1,1⟩} ∧
    optimalSummaries Y B = {⟨0,1,1⟩} := by
  sorry

theorem histories_complete {xs ys : List Bool} (h : PairHistory xs ys) :
    h ∈ histories xs ys := by
  sorry

theorem histories_nodup (xs ys : List Bool) : (histories xs ys).Nodup := by
  sorry

theorem additive_prediction_bound (t : ℕ) (q : ℝ) :
    (t:ℝ)/2 ≤ max (abs (q-7*(t:ℝ))) (abs (q-8*(t:ℝ))) := by
  sorry

theorem interval_width (t : ℕ) (lo hi : ℝ) (hl : lo≤7*(t:ℝ))
    (hh : 8*(t:ℝ)≤hi) : (t:ℝ)≤hi-lo := by
  sorry

theorem no_distance_classifier (t : ℕ) (f : ℕ×ℕ×ℕ → Bool) :
    ¬(f (3*t,2*t,2*t)=false ∧ f (3*t,2*t,2*t)=true) := by
  sorry

end TriplePredictionChallenge
