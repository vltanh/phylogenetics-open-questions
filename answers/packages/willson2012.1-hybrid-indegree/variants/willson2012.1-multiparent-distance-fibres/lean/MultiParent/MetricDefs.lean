module

public import MultiParent.Defs

@[expose] public section
namespace MultiParent

noncomputable section

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

structure Law (p : I → ℝ) : Prop where
  pos : ∀ i, 0 < p i
  sum : ∑ i, p i = 1

/-- A pseudometric on the root and the attachment points, with nonnegative pendants. -/
structure MetricScaffold (M : AttachmentParameters I) : Prop where
  depth : ∀ i, 0 ≤ M.depth i
  pendant : ∀ i, 0 ≤ M.pendant i
  child : 0 ≤ M.child
  diag : ∀ i, M.cross i i = 0
  symm : ∀ i j, M.cross i j = M.cross j i
  nonneg : ∀ i j, 0 ≤ M.cross i j
  outer : ∀ i j, M.cross i j ≤ M.depth i + M.depth j
  side : ∀ i j, M.depth j ≤ M.depth i + M.cross i j
  triangle : ∀ i j k, M.cross j k ≤ M.cross i j + M.cross i k

def decode (p : I → ℝ) (D : AttachmentData I) : AttachmentParameters I :=
  ⟨(fun i => D.rootAnchor i - recoverPendant p D i),
    (fun i j => if i = j then 0 else D.anchorPair i j - recoverPendant p D i -
      recoverPendant p D j),
    recoverPendant p D, recoverAttachmentChild p D⟩

def weightedPendant (D : AttachmentData I) (p : I → ℝ) (i : I) : ℝ :=
  (D.hybridAnchor i - (∑ j, p j * D.anchorPair i j) - D.rootHybrid +
    ∑ j, p j * D.rootAnchor j) / 2

def affineChild (D : AttachmentData I) (p : I → ℝ) : ℝ :=
  D.rootHybrid - (∑ j, p j * D.rootAnchor j) + ∑ i, weightedPendant D p i

/-- The optional calibrations prescribe the private pendant at each index in C. -/
structure Feasible (D : AttachmentData I) (C : Finset I) (b p : I → ℝ) : Prop where
  law : Law p
  diag : ∀ i, D.anchorPair i i = 0
  symm : ∀ i j, D.anchorPair i j = D.anchorPair j i
  outer : ∀ i j, D.anchorPair i j ≤ D.rootAnchor i + D.rootAnchor j
  child : 0 ≤ affineChild D p
  marked : ∀ i ∈ C, weightedPendant D p i = p i * b i
  pendant : ∀ i, 0 ≤ weightedPendant D p i
  depth : ∀ i, weightedPendant D p i ≤ p i * D.rootAnchor i
  side : ∀ i j, i ≠ j →
    2 * weightedPendant D p i ≤ p i * (D.anchorPair i j + D.rootAnchor i - D.rootAnchor j)
  triangle : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    2 * weightedPendant D p i ≤
      p i * (D.anchorPair i j + D.anchorPair i k - D.anchorPair j k)

def mix (p q : I → ℝ) (t : ℝ) (i : I) : ℝ := (1 - t) * p i + t * q i

end

end MultiParent
