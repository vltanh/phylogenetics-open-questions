import Mathlib

namespace RarefactionSpectrum

open Finset

/-- The uniform average over the actual fixed-size subsets of the marked population. -/
noncomputable def sampleMean {α : Type*} (U : Finset α) (m : ℕ)
    (f : Finset α → ℝ) : ℝ :=
  (∑ S ∈ U.powersetCard m, f S) / (U.card.choose m : ℝ)

/-- Zero-one indicator that a subset meets one side of a snip. -/
noncomputable def hit {α : Type*} [DecidableEq α] (A S : Finset α) : ℝ :=
  if Disjoint S A then 0 else 1

noncomputable def rootedPD {α ε : Type*} [DecidableEq α]
    (E : Finset ε) (A : ε → Finset α) (length : ε → ℝ) (S : Finset α) : ℝ :=
  ∑ e ∈ E, length e * hit (A e) S

noncomputable def unrootedPD {α ε : Type*} [DecidableEq α]
    (U : Finset α) (E : Finset ε) (A : ε → Finset α)
    (length : ε → ℝ) (S : Finset α) : ℝ :=
  ∑ e ∈ E, length e * (hit (A e) S * hit (U \ A e) S)

noncomputable def rootedKernel (N a m : ℕ) : ℝ :=
  1 - ((N-a).choose m : ℝ) / (N.choose m : ℝ)

noncomputable def unrootedKernel (N a m : ℕ) : ℝ :=
  if m = 0 then 0 else
    1 - (a.choose m : ℝ) / (N.choose m : ℝ) -
      ((N-a).choose m : ℝ) / (N.choose m : ℝ)

/-- Aggregate real length, with an explicit finite fibre. -/
noncomputable def grouped {ε : Type*} (E : Finset ε) (index : ε → ℕ)
    (length : ε → ℝ) (c : ℕ) : ℝ :=
  ∑ e ∈ E with index e = c, length e

/-- Rooted coefficients use the number of marks outside the distal side: c = N-a.
Only snips with a nonempty distal side are passed to this representation. -/
noncomputable def rootedSpectrum {α ε : Type*} (U : Finset α) (E : Finset ε)
    (A : ε → Finset α) (length : ε → ℝ) (c : ℕ) : ℝ :=
  grouped E (fun e => U.card - (A e).card) length c

/-- Unrooted coefficient c records smaller side size c+1. Empty splits are excluded. -/
noncomputable def unrootedSpectrum {α ε : Type*} (U : Finset α) (E : Finset ε)
    (A : ε → Finset α) (length : ε → ℝ) (c : ℕ) : ℝ :=
  grouped E (fun e => min (A e).card (U.card-(A e).card) - 1) length c

noncomputable def total (n : ℕ) (w : ℕ → ℝ) : ℝ := ∑ c ∈ range n, w c

noncomputable def binomialTransform (n : ℕ) (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ c ∈ range n, w c * (c.choose m : ℝ)

noncomputable def rootedCurve (N : ℕ) (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ c ∈ range N, w c * (1 - (c.choose m : ℝ) / (N.choose m : ℝ))

/-- Descending triangular elimination; values at c ≥ n are immaterial. -/
noncomputable def recover : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, _, _ => 0
  | n+1, g, c =>
      if c = n then g n else
        recover n (fun m => g m - g n * (n.choose m : ℝ)) c

noncomputable def unrootedDeficit (N h : ℕ) (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ c ∈ range h, w c *
    (((c+1).choose m : ℝ) + ((N-(c+1)).choose m : ℝ))

noncomputable def unrootedCurve (N h : ℕ) (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ c ∈ range h, w c * unrootedKernel N (c+1) m

noncomputable def extend (h : ℕ) (w : Fin h → ℝ) (c : ℕ) : ℝ :=
  if hc : c < h then w ⟨c, hc⟩ else 0

/-- Linear observations of a positive spectrum, at any chosen sample depths. -/
noncomputable def observe (N h M : ℕ) (depth : Fin M → ℕ) :
    (Fin h → ℝ) →ₗ[ℝ] (Fin M → ℝ) where
  toFun w j := ∑ i : Fin h, w i * unrootedKernel N (i.val+1) (depth j)
  map_add' u v := by
    funext j
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r u := by
    funext j
    simp [Finset.mul_sum, mul_assoc, smul_eq_mul]

/-- Unlabelled rooted binary shapes, represented with an arbitrary child order. -/
inductive Shape where
  | leaf : Shape
  | fork : Shape → Shape → Shape
  deriving DecidableEq

namespace Shape

def leaves : Shape → ℕ
  | leaf => 1
  | fork l r => leaves l + leaves r

/-- One occurrence per unit-length child edge. -/
def sizes : Shape → Multiset ℕ
  | leaf => 0
  | fork l r => {leaves l, leaves r} + sizes l + sizes r

def cherries : Shape → ℕ
  | leaf => 0
  | fork l r => (if l = leaf ∧ r = leaf then 1 else 0) + cherries l + cherries r

def fiveCherryMass : Shape → ℕ
  | leaf => 0
  | fork l r =>
      (if leaves (fork l r) = 5 then cherries (fork l r) else 0) +
        fiveCherryMass l + fiveCherryMass r

inductive Iso : Shape → Shape → Prop
  | leaf : Iso leaf leaf
  | same {a b c d : Shape} : Iso a c → Iso b d → Iso (fork a b) (fork c d)
  | swap {a b c d : Shape} : Iso a d → Iso b c → Iso (fork a b) (fork c d)

def balancedFour : Shape := fork (fork leaf leaf) (fork leaf leaf)
def combFour : Shape := fork (fork (fork leaf leaf) leaf) leaf
def firstGadget : Shape := fork (fork leaf balancedFour) combFour
def secondGadget : Shape := fork (fork leaf combFour) balancedFour

def grow : ℕ → Shape → Shape
  | 0, t => t
  | k+1, t => fork (grow k t) leaf

/-- Actual descendant leaf sets, with consecutive leaf labels starting at offset. -/
def cutList : Shape → ℕ → List (Finset ℕ)
  | leaf, _ => []
  | fork l r, offset =>
      [Ico offset (offset+leaves l), Ico (offset+leaves l) (offset+leaves l+leaves r)] ++
        cutList l offset ++ cutList r (offset+leaves l)

noncomputable def rootedListPD (cuts : List (Finset ℕ)) (S : Finset ℕ) : ℝ :=
  (cuts.map (fun A => hit A S)).sum

noncomputable def unrootedListPD (U : Finset ℕ) (cuts : List (Finset ℕ))
    (S : Finset ℕ) : ℝ :=
  (cuts.map (fun A => hit A S * hit (U \ A) S)).sum

noncomputable def rootedMean (t : Shape) (m : ℕ) : ℝ :=
  (t.sizes.map (fun a => rootedKernel (leaves t) a m)).sum

noncomputable def unrootedMean (t : Shape) (m : ℕ) : ℝ :=
  (t.sizes.map (fun a => unrootedKernel (leaves t) a m)).sum

end Shape
end RarefactionSpectrum
