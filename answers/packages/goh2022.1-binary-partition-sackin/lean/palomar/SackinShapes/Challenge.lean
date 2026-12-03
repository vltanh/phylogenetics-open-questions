module
public import Mathlib
public section

namespace SackinShapes
open scoped BigOperators

inductive Shape where
  | leaf
  | fork (left right : Shape)
  deriving DecidableEq

def Shape.code : Shape → ℕ
  | .leaf => 0
  | .fork a b => Nat.pair a.code b.code + 1

def Shape.canonical : Shape → Shape
  | .leaf => .leaf
  | .fork a b =>
    let x := a.canonical
    let y := b.canonical
    if x.code ≤ y.code then .fork x y else .fork y x

def Shape.leaves : Shape → ℕ
  | .leaf => 1
  | .fork a b => a.leaves + b.leaves

def Shape.sackin : Shape → ℕ
  | .leaf => 0
  | .fork a b => a.leaves + b.leaves + a.sackin + b.sackin

def atDepth : Shape → ℕ → ℕ
  | .leaf, d => if d = 0 then 1 else 0
  | .fork _ _, 0 => 0
  | .fork a b, d+1 => atDepth a d + atDepth b d

def treesThroughHeight : ℕ → Finset Shape
  | 0 => {.leaf}
  | k+1 =>
    let smaller := treesThroughHeight k
    insert .leaf ((smaller ×ˢ smaller).image
      (fun p => (Shape.fork p.1 p.2).canonical))

def shapes (n : ℕ) : Finset Shape :=
  (treesThroughHeight (n-1)).filter (fun t => t.leaves = n)

def actualTotal (n : ℕ) : ℕ := ∑ t ∈ shapes n, t.sackin

def actualProfile (n d : ℕ) : ℕ := ∑ t ∈ shapes n, atDepth t d

/-- A tuple of bounded naturals, extended by zeros. -/
def entry {k b : ℕ} (x : Fin k → Fin (b+1)) (i : ℕ) : ℕ :=
  if hi : i < k then (x ⟨i, hi⟩).val else 0

def parameter (h : ℕ → ℤ) (m : ℕ → ℕ) (i : ℕ) : ℚ :=
  ((∑ a ∈ Finset.range (i+1), (2:ℚ)^a * (h a : ℚ)) +
    2 * ∑ a ∈ Finset.range i, (2:ℚ)^a * (m a : ℚ)) / (2:ℚ)^i

def weight (k : ℕ) (m : ℕ → ℕ) (h : ℕ → ℤ) : ℚ :=
  ∏ i ∈ Finset.range k,
    (∏ t ∈ Finset.range (m i), parameter h m i + 2 * (t : ℚ)) /
      (Nat.factorial (m i) : ℚ)

noncomputable def closedCoeff (s : ℕ) (h : ℕ → ℤ) : ℚ :=
  let k := s.log2 + 1
  ∑ x : Fin k → Fin (s+1),
    if (∑ i : Fin k, 2^i.val * (x i).val) = s
    then weight k (entry x) h else 0

def segment (j i : ℕ) : ℤ := if i ≤ j then 1 else 0

noncomputable def closedTotal (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n.log2+1),
    (∑ a ∈ Finset.range (j+1), closedCoeff (n-2^j)
      (fun i => segment j i + if i = a then 1 else 0)) -
      closedCoeff (n-2^j) (segment j)

noncomputable def closedProfile (n d : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (min n.log2 d + 1),
    ∑ k : Fin (j+1) → Fin (d+1),
      if (∑ i, (k i).val) = d-j then
        ∑ v : Fin (j+1) → Fin (d+1),
          if ∀ i, v i ≤ k i then
            (-1 : ℚ) ^ (∑ i, (v i).val) *
              (∏ i, ((k i).val.choose (v i).val : ℚ)) *
              closedCoeff (n-2^j) (fun i => -(entry v i : ℤ))
          else 0
      else 0

/-- The coefficient of 1 - B(z^(2^i)) at degree q. -/
def shapeUnitCoeff (i q : ℕ) : ℚ :=
  if q = 0 then 1 else if 2^i ∣ q then -((shapes (q/2^i)).card : ℚ) else 0

end SackinShapes

namespace SackinShapesChallenge
open SackinShapes
open scoped BigOperators

theorem shapes_exact (n : ℕ) (t : Shape) :
    t ∈ shapes n ↔ t.canonical = t ∧ t.leaves = n := by
  sorry

theorem total_formula (n : ℕ) (hn : 1 ≤ n) :
    (actualTotal n : ℚ) = closedTotal n := by
  sorry

theorem product_coefficient (s k : ℕ) (h : ℕ → ℤ) (hSupport : ∀ i, k ≤ i → h i = 0)
    (u : ℕ → (PowerSeries ℚ)ˣ)
    (hu : ∀ i q, PowerSeries.coeff q (u i : PowerSeries ℚ) = shapeUnitCoeff i q) :
    PowerSeries.coeff s
      (↑(∏ i ∈ Finset.range k, (u i) ^ (-(h i))) : PowerSeries ℚ) =
      closedCoeff s h := by
  sorry

theorem profile_formula (n d : ℕ) (hn : 1 ≤ n) :
    (actualProfile n d : ℚ) = closedProfile n d := by
  sorry

end SackinShapesChallenge
