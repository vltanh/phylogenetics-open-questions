module
public import Mathlib
@[expose] public section
noncomputable section
namespace StarRefinement

abbrev Col (α : Type*) (k : Nat) := Fin k → Option α
abbrev Aln (α : Type*) (k : Nat) := List (Col α k)
abbrev PairCol (α : Type*) := Option α × Option α
abbrev Price (α : Type*) := Option α → Option α → ℝ

def clean (A : Aln α k) := ∀ q ∈ A, ∃ i, (q i).isSome
def word (A : Aln α k) (i : Fin k) := A.filterMap (fun q => q i)
def aligns (A : Aln α k) (w : Fin k → List α) := clean A ∧ ∀ i, word A i = w i

def proj (A : Aln α k) (c i : Fin k) : List (PairCol α) :=
  (A.map (fun q => (q c, q i))).filter (fun x => x.1.isSome || x.2.isSome)

def pairLegal (P : List (PairCol α)) (u v : List α) :=
  (∀ q ∈ P, q.1.isSome || q.2.isSome) ∧ P.filterMap Prod.fst = u ∧ P.filterMap Prod.snd = v

def pairCost (d : Price α) (P : List (PairCol α)) := (P.map (fun q => d q.1 q.2)).sum

def distance (d : Price α) (u v : List α) : ℝ :=
  sInf {y | ∃ P, pairLegal P u v ∧ pairCost d P = y}

def priceColumn (d : Price α) (b : Fin k → Nat) (q : Col α k) : ℝ :=
  ∑ i, ∑ j, if i < j then (b i : ℝ) * b j * d (q i) (q j) else 0

def cost (d : Price α) (b : Fin k → Nat) (A : Aln α k) :=
  (A.map (priceColumn d b)).sum

def optimum (d : Price α) (b : Fin k → Nat) (w : Fin k → List α) : ℝ :=
  sInf {y | ∃ A, aligns A w ∧ cost d b A = y}

def good (d : Price α) := (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = d y x) ∧ ∀ x, d x x = 0
def metric (d : Price α) := good d ∧ (∀ x y z, d x z ≤ d x y + d y z) ∧ ∀ x y, d x y = 0 → x = y

structure Profile (α : Type*) (k p : Nat) where
  center : Fin k
  anchors : Fin p → Col α k
  slots : Fin (p+1) → Fin k → List α
  anchors_live : ∀ a, (anchors a center).isSome
  slots_empty : ∀ a, slots a center = []

def interleave {β : Type*} (s : Fin (p+1) → List β) (a : Fin p → β) : List β :=
  (List.finRange p).flatMap (fun j => s j.castSucc ++ [a j]) ++ s (Fin.last p)

def prescribed (T : Profile α k p) (i : Fin k) : List (PairCol α) :=
  interleave (fun j => (T.slots j i).map (fun x => (none,some x)))
    (fun j => (T.anchors j T.center,T.anchors j i))

def compatible (T : Profile α k p) (A : Aln α k) :=
  clean A ∧ ∀ i, proj A T.center i = prescribed T i

def refineValue (T : Profile α k p) (d : Price α) :=
  sInf {y | ∃ A, compatible T A ∧ cost d (fun _ => 1) A = y}

def multiplicity (g : Fin k → Option (Fin h)) (a : Option (Fin h)) :=
  (Finset.univ.filter (fun i => g i = a)).card

def grouped (g : Fin k → Option (Fin h)) (v : Fin h → List α) (i : Fin k) :=
  (g i).elim [] v

def emptyOffset (d : Price α) (g : Fin k → Option (Fin h)) (v : Fin h → List α) : ℝ :=
  (multiplicity g none : ℝ) * ∑ a, (multiplicity g (some a) : ℝ) *
    ((v a).map (fun x => d (some x) none)).sum

def prefixWords (v : Fin h → List α) (x : Fin h → Nat) (i : Fin h) := (v i).take (x i)
def previous (x : Fin h → Nat) (J : Finset (Fin h)) (i : Fin h) := if i ∈ J then x i - 1 else x i
def lastCol (v : Fin h → List α) (x : Fin h → Nat) (J : Finset (Fin h)) (i : Fin h) :=
  if i ∈ J then (v i)[x i - 1]? else none

def starSum (d : Price α) (w : Fin k → List α) (c : Fin k) := ∑ i, distance d (w c) (w i)
def lower (d : Price α) (w : Fin k → List α) : ℝ :=
  ∑ i, ∑ j, if i < j then distance d (w i) (w j) else 0
def optimalSpokes (d : Price α) (w : Fin k → List α) (c : Fin k) (A : Aln α k) :=
  aligns A w ∧ ∀ i, pairCost d (proj A c i) = distance d (w c) (w i)
def starValue (d : Price α) (w : Fin k → List α) (c : Fin k) : ℝ :=
  sInf {y | ∃ A, optimalSpokes d w c A ∧ cost d (fun _ => 1) A = y}
def unitPrice {α : Type*} [DecidableEq α] : Price α := fun x y => if x = y then 0 else 1
abbrev Mark := Option Bool
def gadget (w : Fin m → List Bool) (i : Fin (2*m+1)) : List Mark :=
  if i.val = 0 then [some false,none] else if h : i.val ≤ m then [none]
  else [some false,none] ++ (w ⟨i.val-(m+1),by
    apply Nat.sub_lt_left_of_lt_add (Nat.succ_le_of_lt (Nat.lt_of_not_ge h))
    simpa only [Nat.two_mul,Nat.add_right_comm m 1 m] using i.isLt⟩).map some
def offset (w : Fin m → List Bool) : Nat := m*(m+1)+(m+1)*∑ i,(w i).length

end StarRefinement
