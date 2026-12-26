import Mathlib

namespace GapBudget

def PositiveRuns (a : List ℕ) : Prop := ∀ x ∈ a, 0 < x

/-- Algorithm 9, including its explicit sign(0) = 0 case. -/
def sourceMorph (m n p d : ℕ) : ℕ :=
  if m < n then m + ((n - m + 1) * p) / d
  else if n < m then m - ((m - n + 1) * p) / d
  else m

/-- At r=0 no prefix is merged, but A₁ is still morphed. -/
def mergeCount (k p d : ℕ) : ℕ := max 1 ((k * p + d - 1) / d)

/-- The common-parameter Algorithm 10 described below Algorithm 13. -/
def sourceMerge (a : List ℕ) (n p d : ℕ) : List ℕ :=
  let q := mergeCount a.length p d
  sourceMorph (a.take q).sum n p d :: a.drop q

/-- Algorithm 10 when its two random calls are independent. -/
def sourceMergeIndependent (a : List ℕ) (n pu du pv dv : ℕ) : List ℕ :=
  let q := mergeCount a.length pu du
  sourceMorph (a.take q).sum n pv dv :: a.drop q

/-- The maximizing cut in the equal-total problem, for M ≥ k ≥ 2. -/
def peakCut (m k : ℕ) : ℕ := min (k - 1) ((m + 1) / 2)

def peakExcess (m k : ℕ) : ℕ :=
  let q := peakCut m k
  (q * (m - q + 1)) / k

/-- One long final run, all preceding runs of length one. -/
def extremalRuns (m k : ℕ) : List ℕ :=
  List.replicate (k - 1) 1 ++ [m - (k - 1)]

/-- Quotient/remainder streaming form of cumulative-floor rounding. -/
def quotas (d carry : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (carry + x) / d :: quotas d ((carry + x) % d) xs

def finalCarry (d carry : ℕ) : List ℕ → ℕ
  | [] => carry
  | x :: xs => finalCarry d ((carry + x) % d) xs

/-- The integer numerator at each residue slot. -/
def tokens (p d : ℕ) : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => ((d - p) * a + p * b) :: tokens p d as bs
  | _, _ => []

/-- Replacement for mapping(A,B,p/d), applied to one row's gap-slot counts. -/
def interpolate (a b : List ℕ) (p d : ℕ) : List ℕ :=
  quotas d 0 (tokens p d a b)

def widthBlend (w v p d : ℕ) : ℕ := ((d - p) * w + p * v) / d

/-- Missing slots mean zero. Any terminal extra slots are concatenated.
For valid row encodings there are exactly word.length + 1 slots. -/
def render {α : Type*} : List α → List ℕ → List (Option α)
  | [], gs => List.replicate gs.sum none
  | a :: as, [] => some a :: render as []
  | a :: as, g :: gs => List.replicate g none ++ some a :: render as gs

def ungap {α : Type*} (row : List (Option α)) : List α := row.filterMap id

/-- The three widths in one corrected cognitive/social update. -/
def swarmWidth (w personal global p₁ d₁ p₂ d₂ pc dc : ℕ) : ℕ :=
  widthBlend (widthBlend w personal p₁ d₁)
    (widthBlend w global p₂ d₂) pc dc

/-- All widths obtainable from initial particles by finite corrected mappings.
Selecting an archived state introduces no new width. All three update stages
are applications of the blend constructor. -/
inductive GeneratedWidth (initial : List ℕ) : ℕ → Prop
  | seed (w : ℕ) (hw : w ∈ initial) : GeneratedWidth initial w
  | blend {w v : ℕ} (p d : ℕ) (hd : 0 < d) (hp : p ≤ d)
      (hw : GeneratedWidth initial w) (hv : GeneratedWidth initial v) :
      GeneratedWidth initial (widthBlend w v p d)

def rowChoices {α : Type*} : ℕ → List α → List (List (Option α))
  | 0, [] => [[]]
  | 0, _ :: _ => []
  | w+1, [] => [List.replicate (w+1) none]
  | w+1, x :: xs =>
    (rowChoices w xs).map (List.cons (some x)) ++
    (rowChoices w (x :: xs)).map (List.cons none)

def layouts {α : Type*} (w : ℕ) : List (List α) → List (List (List (Option α)))
  | [] => [[]]
  | x :: xs => (rowChoices w x).flatMap fun r => (layouts w xs).map (List.cons r)

def sweep {α : Type*} (cap : ℕ) (xs : List (List α)) :=
  (List.range (cap+1)).flatMap fun w => (layouts w xs).map (Prod.mk w)

def admissible {α : Type*} (cap : ℕ) (xs : List (List α))
    (z : ℕ × List (List (Option α))) : Prop :=
  z.1 ≤ cap ∧ z.2.map ungap = xs ∧ ∀ r ∈ z.2, r.length = z.1

def best {β : Type*} {S : Type*} [LinearOrder S] (f : β → S) (b : β) : List β → β
  | [] => b
  | x :: xs => best f (if f b < f x then x else b) xs

end GapBudget
