import Mathlib

namespace AnchorTAMS
variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- The weight of a backward arc under the rank order (larger is earlier). -/
def bad (s t : ι → Fin n) (w : ι → ℕ) (r : Fin n → ℕ) (i : ι) : ℕ :=
  if r (t i) < r (s i) then 0 else w i

def backward (s t : ι → Fin n) (w : ι → ℕ) (r : Fin n → ℕ) : ℕ :=
  ∑ i, bad s t w r i

/-- Depths of the anchor LCAs and weighted losses of an arbitrary output tree.
When depths tie, the actual triplet is unresolved or conflicts off the anchor.
Only the lower bound is needed; the relaxed rank model has the same optimum. -/
def Valid (s t : ι → Fin n) (w : ι → ℕ) (d : Fin n → ℕ) (c : ι → ℕ) : Prop :=
  ∀ i, (d (t i) < d (s i) → c i = 0) ∧
       (d (s i) < d (t i) → c i = 2 * w i) ∧
       (d (s i) = d (t i) → w i ≤ c i)

def key (d tie : Fin n → ℕ) (x : Fin n) : ℕ :=
  d x * (n + 1) + tie x

end AnchorTAMS
