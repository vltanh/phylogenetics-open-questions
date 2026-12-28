module

public import MultiParent.CoreDefs

@[expose] public section
namespace MultiParent

noncomputable section

open scoped BigOperators

variable {I : Type*} [DecidableEq I]

/-- Shared depth between arm bases. -/
def overlap (K : Core I) (i j : I) : ℝ :=
  (K.height i + K.height j - K.cross i j) / 2

/-- Rooted tree condition on the base distances, with repeated bases allowed. -/
structure TreeCore (K : Core I) : Prop where
  metric : MetricScaffold (ground K)
  nested : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    min (overlap K i j) (overlap K j k) ≤ overlap K i k

def row (K : Core I) (i : I) (d : ℝ) (j : I) : ℝ :=
  if j = i then d else overlap K i j

def coalesce (z : I → ℝ) (u v j : I) : ℝ :=
  z j + if j = u then z v else 0

structure Cherry (K : Core I) (S : Finset I) (u v : I) : Prop where
  left : u ∈ S
  right : v ∈ S
  ne : u ≠ v
  top : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → overlap K i j ≤ overlap K u v

def supporting (K : Core I) (S : Finset I) (z : I → ℝ) (i : I) : Prop :=
  ∀ d : ℝ, 0 ≤ d → (∀ j ∈ S, j ≠ i → overlap K i j ≤ d) →
    0 ≤ ∑ j ∈ S, row K i d j * z j

/-- A calibrated row has the root overlap with the private pendant removed. -/
def design (D : AttachmentData I) (b : I → ℝ) (i j : I) : ℝ :=
  (D.rootAnchor i + D.rootAnchor j - D.anchorPair i j) / 2 -
    if j = i then b i else 0

def UniqueGraft [Fintype I] (K : Core I) (C : Finset I) (a b p : I → ℝ) (c : ℝ) : Prop :=
  ∀ q x y e, PositiveGraft C b q x y e →
    attachmentData q (graft K x y e) = attachmentData p (graft K a b c) →
    q = p ∧ x = a ∧ y = b ∧ e = c

end

end MultiParent
