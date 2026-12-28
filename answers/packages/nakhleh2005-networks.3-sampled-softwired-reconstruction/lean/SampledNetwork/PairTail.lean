module

public import SampledNetwork.Thinning
public import SampledNetwork.Sample

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

namespace Proof

/-- Theorem `thm:tail`. A binomial tail bound for every replacement budget. -/
theorem pair_tail {V X Ω : Type} [Fintype V] [DecidableEq V] [Fintype X]
    [DecidableEq X] [Fintype Ω] {m : ℕ} (N : Network V X)
    (hN : N.binary) (τ : V → ℕ) (ht : N.temporal τ) (k : ℕ) (level : N.levelAtMost k)
    (w : Fin m → Ω → ℝ) (sw : Fin m → Ω → V → V)
    (nonneg : ∀ i x, 0 ≤ w i x) (total : ∀ i, (∑ x, w i x) = 1)
    (legal : ∀ i x, N.legalSwitch (sw i x)) (α β : ℝ)
    (hα : 0 < α) (hβ : 0 < β ∧ β ≤ 1) (law : N.marginal w sw β)
    (R : Fin m → Ω → Finset (Duo X))
    (hα1 : α ≤ 1) (showing : retain w (fun i x => N.pairs (sw i x)) R α)
    (b : ℕ) (D : (Fin m → Ω) → Fin m → Finset (Duo X))
    (change : ∀ a, changeCount (fun i => R i (a i)) (D a) ≤ b) :
    productMass w (fun a => decode (recovered b (D a)) ≠ N.hierarchy) ≤
      (((2+3*k) * (Fintype.card X-1) : ℕ) : ℝ) * sparseTail m (α*β) b := by
  have nn : 0 ≤ sparseTail m (α*β) b := by
    have h : α * β ≤ 1 := (mul_le_of_le_one_left hβ.1.le hα1).trans hβ.2
    apply sum_nonneg
    intro a _
    apply prod_nonneg
    intro i _
    split
    · exact (mul_pos hα hβ.1).le
    exact sub_nonneg.mpr h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hN.required_count level)) nn)
  exact protocol nonneg N.required N.possible N.required (fun p i x => p ∈ R i x) R
    (fun i x => Subset.trans (showing.1 i x) (Network.sound_pair (legal _ _)))
    (fun p hp => ⟨p,hp,fun _ _ => id⟩) D change (fun Q => decode Q ≠ N.hierarchy)
    (fun Q lo up => not_not.mpr (decode_pairs N hN τ ht Q lo up))
    (fun p mp => trial_tail _ (mul_pos hα hβ.1) nonneg total
      (retention hα showing (hN.frequent_pair law legal hβ.2 nonneg total p mp)))

end Proof

end

end SampledNetwork
