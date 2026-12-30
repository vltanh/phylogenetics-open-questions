module

public import HorizontalHybrid

set_option autoImplicit false

@[expose] public section

namespace HorizontalHybridChallenge
open HorizontalHybrid Finset

theorem admissible_iff_screen (G : Network) (hG : IsSimpleBinaryCactus G) (e : Edge G) :
    AdmissibleRoot G e ↔ Screen G e := by
  exact Proof.admissible_iff_screen G hG e

theorem physical_hybrid_zero (G : Network) (f : OrdinaryEdge G → ℝ)
    (e : Edge G) (he : e ∈ G.hybrid) : physicalLengths G f e = 0 := by
  exact Proof.physical_hybrid_zero G f e he

theorem constrained_vectors (G : Network) (v : Edge G → ℝ) :
    (∃! f, physicalLengths G f = v) ↔ ∀ e ∈ G.hybrid, v e = 0 := by
  exact Proof.constrained_vectors G v

theorem network_dimension (G : Network) (hG : IsSimpleBinaryCactus G) :
    G.edges = Fintype.card (OrdinaryEdge G) +
      2 * (G.hybrid.image (fun e => (G.endpoint e).2)).card := by
  exact Proof.network_dimension G hG

theorem physical_grid_counts (m r s b : ℕ) :
    Fintype.card ((Fin m → Fin s) × (Fin r → Fin b)) = s ^ m * b ^ r ∧
    Fintype.card ((Fin (m + 2 * r) → Fin s) × (Fin r → Fin b)) =
      s ^ (m + 2 * r) * b ^ r := by
  exact Proof.physical_grid_counts m r s b

theorem scheduled_law {K m r : ℕ} {a L : ℝ}
    (z : Schedule K m r) (ha : 0 ≤ a)
    (x y : Parameters m r) (hx : InBox a L x) (hy : InBox a L y) :
    IsCF K (scheduledCF z x) ∧
    (∀ q i, floorCF m L ≤ scheduledCF z x q i) ∧
    ∀ q i, |scheduledCF z x q i - scheduledCF z y q i| ≤ gap x y := by
  exact Proof.scheduled_law z ha x y hx hy

theorem log_grid {T : Type*} [Fintype T] [Nonempty T]
    {K M mmax rmax : ℕ} {a L δℓ δγ : ℝ}
    (model : ComponentModels T K M a L) (c : QuartetTable K)
    (hc : IsCF K c) (haL : a ≤ L)
    (hm : ∀ t, model.m t ≤ mmax) (hr : ∀ t, model.r t ≤ rmax)
    (hδℓ : 0 ≤ δℓ) (hδγ : 0 ≤ δγ)
    (S B : Finset ℝ) (hS : Covers S a L δℓ) (hB : Covers B 0 1 δγ) :
    ∃ (t₀ t₁ : T) (x₀ : Parameters (model.m t₀) (model.r t₀))
        (x₁ : Parameters (model.m t₁) (model.r t₁)),
      InBox a L x₀ ∧ OnGrid S B x₁ ∧
      (∀ (t : T) (y : Parameters (model.m t) (model.r t)), InBox a L y →
        deviance K c ((model.law t₀).cf x₀) ≤ deviance K c ((model.law t).cf y)) ∧
      (∀ (t : T) (y : Parameters (model.m t) (model.r t)), OnGrid S B y →
        deviance K c ((model.law t₁).cf x₁) ≤ deviance K c ((model.law t).cf y)) ∧
      0 ≤ deviance K c ((model.law t₁).cf x₁) - deviance K c ((model.law t₀).cf x₀) ∧
      deviance K c ((model.law t₁).cf x₁) - deviance K c ((model.law t₀).cf x₀) ≤
        100 * (K : ℝ) * Real.log
          (1 + (6 * (mmax : ℝ) * δℓ + 4 * (rmax : ℝ) * δγ) / floorCF M L) := by
  exact Proof.log_grid model c hc haL hm hr hδℓ hδγ S B hS hB

theorem grid_error {T : Type*} [Fintype T] [Nonempty T]
    {K M mmax rmax : ℕ} {a L δℓ δγ : ℝ}
    (model : ComponentModels T K M a L) (c : QuartetTable K)
    (hc : IsCF K c) (ha : 0 < a) (haL : a ≤ L)
    (hm : ∀ t, model.m t ≤ mmax) (hr : ∀ t, model.r t ≤ rmax)
    (hδℓ : 0 ≤ δℓ) (hδγ : 0 ≤ δγ)
    (S B : Finset ℝ) (hS : Covers S a L δℓ) (hB : Covers B 0 1 δγ) :
    ∃ (t₀ t₁ : T) (x₀ : Parameters (model.m t₀) (model.r t₀))
        (x₁ : Parameters (model.m t₁) (model.r t₁)),
      InBox a L x₀ ∧ OnGrid S B x₁ ∧
      (∀ (t : T) (y : Parameters (model.m t) (model.r t)), InBox a L y →
        deviance K c ((model.law t₀).cf x₀) ≤ deviance K c ((model.law t).cf y)) ∧
      (∀ (t : T) (y : Parameters (model.m t) (model.r t)), OnGrid S B y →
        deviance K c ((model.law t₁).cf x₁) ≤ deviance K c ((model.law t).cf y)) ∧
      0 ≤ deviance K c ((model.law t₁).cf x₁) - deviance K c ((model.law t₀).cf x₀) ∧
      deviance K c ((model.law t₁).cf x₁) - deviance K c ((model.law t₀).cf x₀) ≤
        300 * (K : ℝ) * Real.exp (6 * (M : ℝ) * L) *
          (6 * (mmax : ℝ) * δℓ + 4 * (rmax : ℝ) * δγ) := by
  exact Proof.grid_error model c hc ha haL hm hr hδℓ hδγ S B hS hB

theorem scheduled_grid {T : Type*} [Fintype T] [Nonempty T]
    {K mmax rmax : ℕ} {a L δℓ δγ : ℝ}
    (m r : T → ℕ) (z : ∀ t, Schedule K (m t) (r t)) (c : QuartetTable K)
    (hc : IsCF K c) (ha : 0 ≤ a) (haL : a ≤ L)
    (hm : ∀ t, m t ≤ mmax) (hr : ∀ t, r t ≤ rmax)
    (hδℓ : 0 ≤ δℓ) (hδγ : 0 ≤ δγ)
    (S B : Finset ℝ) (hS : Covers S a L δℓ) (hB : Covers B 0 1 δγ) :
    ∃ (t₀ t₁ : T) (x₀ : Parameters (m t₀) (r t₀))
        (x₁ : Parameters (m t₁) (r t₁)),
      InBox a L x₀ ∧ OnGrid S B x₁ ∧
      (∀ (t : T) (y : Parameters (m t) (r t)), InBox a L y →
        deviance K c (scheduledCF (z t₀) x₀) ≤ deviance K c (scheduledCF (z t) y)) ∧
      (∀ (t : T) (y : Parameters (m t) (r t)), OnGrid S B y →
        deviance K c (scheduledCF (z t₁) x₁) ≤ deviance K c (scheduledCF (z t) y)) ∧
      0 ≤ deviance K c (scheduledCF (z t₁) x₁) - deviance K c (scheduledCF (z t₀) x₀) ∧
      deviance K c (scheduledCF (z t₁) x₁) - deviance K c (scheduledCF (z t₀) x₀) ≤
        100 * (K : ℝ) * Real.log
          (1 + (6 * (mmax : ℝ) * δℓ + 4 * (rmax : ℝ) * δγ) / floorCF mmax L) := by
  exact Proof.scheduled_grid m r z c hc ha haL hm hr hδℓ hδγ S B hS hB

end HorizontalHybridChallenge
