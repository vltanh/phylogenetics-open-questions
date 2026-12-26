module

public import IntervalRF.Collision

@[expose] public section

namespace IntervalRF

open Finset

variable {α G : Type*} [Fintype α] [DecidableEq α] [AddCommGroup G]

/-- Prefix sets use a half-open right endpoint. -/
def below (p : α → ℕ) (r : ℕ) : Finset α := Finset.univ.filter fun x => p x < r

def prefixSum (p : α → ℕ) (w : α → G) (r : ℕ) : G := ∑ x ∈ below p r, w x

/-- An interval fingerprint needs two prefix lookups, even across different leaf orders. -/
def intervalFingerprint (p : α → ℕ) (w : α → G) (I : Interval) : G :=
  if I.1 ≤ I.2 then prefixSum p w (I.2 + 1) - prefixSum p w I.1 else 0

/-- Prefix differences are exactly the additive weight of the interval's leaves. -/
theorem intervalFingerprint_eq (p : α → ℕ) (w : α → G) (I : Interval) :
    intervalFingerprint p w I = ∑ x ∈ block p I, w x := by
  unfold intervalFingerprint
  split_ifs with h
  · have hsub : below p I.1 ⊆ below p (I.2 + 1) := by
      intro x hx
      simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      omega
    have heq : block p I = below p (I.2 + 1) \ below p I.1 := by
      ext x
      simp only [block, below, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff]
      omega
    rw [heq]
    exact (Finset.sum_sdiff_eq_sub hsub).symm
  · have heq : block p I = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      simp only [block, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      omega
    simp [heq]

/-- The prefix implementation computes the global fingerprint without expanding any cluster. -/
theorem prefix_fingerprint_eq (p : α → ℕ) (w : α → G) (A : Finset Interval)
    (hA : DisjointBlocks p A) :
    (∑ I ∈ A, intervalFingerprint p w I) = fingerprint w (cluster p A) := by
  simp_rw [intervalFingerprint_eq]
  unfold fingerprint cluster
  exact (Finset.sum_biUnion hA).symm

end IntervalRF
