import Smuve.Defs

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace SmuveChallenge

open Smuve

theorem causal_partition {J : Type} [Fintype J]
    (z g : ℕ → ℝ) (target : ℕ) (sources : J → Finset ℕ)
    (hcover : ∀ k < target, ∃! block : J, k ∈ sources block)
    (hpast : ∀ block k, k ∈ sources block → k < target) :
    (∑ block, ∑ k ∈ sources block, z k * g (target - k)) =
      ∑ k ∈ Finset.range target, z k * g (target - k) := by
  sorry

theorem geometric_stream_update (z : ℕ → ℝ) (d q : ℝ) (j : ℕ) :
    lookback z d q (j + 1) = q * lookback z d q j + d * z j := by
  sorry

theorem positive_gap_kernel (s : ℝ) (hs : 1 < s) :
    ∃ C > 0, ∀ (L : ℕ) (ε : ℝ), 2 ≤ L → 0 < ε → ε < 1/2 →
      ∃ (r : ℕ) (d q : Fin r → ℝ),
        (r : ℝ) ≤ C * Real.log (1 / ε) * (Real.log L + Real.log (1 / ε)) ∧
        (∀ l, 0 < d l ∧ 0 < q l ∧ q l < 1) ∧
        (∀ k : ℕ, 1 ≤ k → geometricSum d q k ≤ gapKernel s k) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ L →
          ((1 - ε) / (1 + ε)) * gapKernel s k ≤ geometricSum d q k) ∧
        (∑ l, d l / (1 - q l)) ≤ 1 := by
  sorry

theorem signed_log_kernel (s : ℝ) (hs : 1 < s)
    (L : ℕ) (hL : 2 ≤ L) (δ : ℝ) (hδ : 0 < δ ∧ δ < 1/2) :
    ∃ (r : ℕ) (d q : Fin r → ℝ), (∀ l, 0 < q l ∧ q l < 1) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ L →
        |geometricSum d q k - gapKernel s k * Real.log k| ≤ δ * gapKernel s k := by
  sorry

theorem product_domination (w v : ℕ → ℝ) (A : ℝ) (hA : 0 ≤ A ∧ A ≤ 1)
    (edges : List ℕ) (B : ℕ) (hB : edges.length ≤ B)
    (h : ∀ e ∈ edges, 0 ≤ w e ∧ A * w e ≤ v e ∧ v e ≤ w e) :
    A ^ B * eventPathWeight w edges ≤ eventPathWeight v edges ∧
      eventPathWeight v edges ≤ eventPathWeight w edges := by
  sorry

theorem first_exit_aggregation {F I : Type} [Fintype F] [Fintype I] [DecidableEq I]
    (p : F → ℝ) (exit : F → I) (bound «prefix» : I → ℝ)
    (h : ∀ i, (∑ f : F, if exit f = i then p f else 0) ≤ «prefix» i * bound i) :
    totalWeight p ≤ ∑ i, «prefix» i * bound i := by
  sorry

theorem corridor_certificate {F : Type} [Fintype F]
    (w v restricted : F → ℝ) (A E : ℝ)
    (hA : 0 < A ∧ A ≤ 1) (hE : 0 ≤ E)
    (hweight : ∀ f, 0 ≤ w f ∧ A * w f ≤ v f ∧ v f ≤ w f)
    (hcut : ∀ f, restricted f = 0 ∨ restricted f = v f)
    (hpos : 0 < totalWeight restricted)
    (hexit : totalWeight v - totalWeight restricted ≤ E) :
    totalWeight restricted ≤ totalWeight w ∧
      totalWeight w ≤ (totalWeight restricted + E) / A ∧
      posteriorTV w restricted ≤ 1 - A + E / (totalWeight restricted + E) := by
  sorry

theorem log_mark_error (g v h : ℕ → ℝ) (k L : ℕ)
    (hk : 1 ≤ k) (hL : k ≤ L) (A δ : ℝ)
    (hA : 0 < A ∧ A ≤ 1) (hδ : 0 ≤ δ) (hg : 0 < g k)
    (hv : A * g k ≤ v k ∧ v k ≤ g k)
    (hh : |h k - g k * Real.log k| ≤ δ * g k) :
    |markedGapReward v h k - Real.log k| ≤ (δ + (1 - A) * Real.log L) / A := by
  sorry

end SmuveChallenge
