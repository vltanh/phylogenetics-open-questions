module

public import SampledNetwork.Applications

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section



namespace Proof

/-- Theorem `thm:joint`. Occasional joint reports suffice for compressed topology recovery. -/
theorem sampled_pairs {V X Ω : Type} [Fintype V] [DecidableEq V] [Fintype X]
    [DecidableEq X] [Fintype Ω] {m : ℕ} (N : Network V X)
    (hN : N.binary) (τ : V → ℕ) (ht : N.temporal τ) (k : ℕ) (level : N.levelAtMost k)
    (w : Fin m → Ω → ℝ) (sw : Fin m → Ω → V → V)
    (nonneg : ∀ i x, 0 ≤ w i x) (total : ∀ i, (∑ x, w i x) = 1)
    (legal : ∀ i x, N.legalSwitch (sw i x)) (α β : ℝ)
    (hα : 0 < α) (hβ : 0 < β ∧ β ≤ 1) (law : N.marginal w sw β)
    (R : Fin m → Ω → Finset (Duo X))
    (showing : retain w (fun i x => N.pairs (sw i x)) R α) :
    productMass w (fun a => decode (recovered 0 (fun i => R i (a i))) ≠ N.hierarchy) ≤
      (((2+3*k) * (Fintype.card X-1) : ℕ) : ℝ) * Real.exp (-(m : ℝ) * (α*β)) ∧
    ∀ (b : ℕ) (D : (Fin m → Ω) → Fin m → Finset (Duo X)),
      (∀ a, changeCount (fun i => R i (a i)) (D a) ≤ b) → 2 * (b : ℝ) < m * (α*β) →
      productMass w (fun a => decode (recovered b (D a)) ≠ N.hierarchy) ≤
        (((2+3*k) * (Fintype.card X-1) : ℕ) : ℝ) * risk m (α*β) b := by
  exact both_bounds (mul_pos hα hβ.1) nonneg total N.required N.possible R
    (fun i x => Subset.trans (showing.1 i x) (Network.sound_pair (legal _ _)))
    (fun p mp => retention hα showing (hN.frequent_pair law legal hβ.2 nonneg total p mp))
    (fun Q => decode Q ≠ N.hierarchy)
    (fun Q lo up => not_not.mpr (decode_pairs N hN τ ht Q lo up)) _ (hN.required_count level)

/-- Theorem `thm:pooledsample`. Recovering the pooled support needs only marginal retention. -/
theorem sampled_clusters {V X Ω : Type} [Fintype V] [DecidableEq V] [Fintype X]
    [DecidableEq X] [Fintype Ω] {m : ℕ} (N : Network V X)
    (hN : N.binaryTreeChild) (k : ℕ) (level : N.levelAtMost k)
    (w : Fin m → Ω → ℝ) (sw : Fin m → Ω → V → V)
    (nonneg : ∀ i x, 0 ≤ w i x) (total : ∀ i, (∑ x, w i x) = 1)
    (legal : ∀ i x, N.legalSwitch (sw i x)) (α β : ℝ)
    (hα : 0 < α) (hβ : 0 < β ∧ β ≤ 1) (law : N.marginal w sw β)
    (R : Fin m → Ω → Finset (Finset X))
    (showing : retain w (fun i x => N.projectedClusters (sw i x) univ) R α) :
    productMass w (fun a => recovered 0 (fun i => R i (a i)) ≠ N.softwired) ≤
      (((4 * Fintype.card X - 3) * 2^k : ℕ) : ℝ) * Real.exp (-(m : ℝ) * (α*β)) ∧
    ∀ (b : ℕ) (D : (Fin m → Ω) → Fin m → Finset (Finset X)),
      (∀ a, changeCount (fun i => R i (a i)) (D a) ≤ b) → 2 * (b : ℝ) < m * (α*β) →
      productMass w (fun a => recovered b (D a) ≠ N.softwired) ≤
        (((4 * Fintype.card X - 3) * 2^k : ℕ) : ℝ) * risk m (α*β) b := by
  refine both_bounds (mul_pos hα hβ.1) nonneg total N.softwired N.softwired R ?_ ?_
    (· ≠ N.softwired) (fun _ l u => not_not.mpr (Subset.antisymm u l)) _ (hN.soft_bound level)
  · intro i x C m
    exact mem_filter.mpr ⟨mem_univ _,_,legal _ _,showing.1 i x m⟩
  intro C m
  apply retention hα showing
  intro i
  rcases local_cluster N hN C m with all|⟨B,hB,big,s,hs,f⟩
  · exact hβ.2.trans (mass_all (total i) fun x => all _ (legal i x)).ge
  exact le_trans (law _ hB big s hs i)
    (mass_mono (nonneg i) fun x e => f _ (legal i x) e)

end Proof

end

end SampledNetwork
