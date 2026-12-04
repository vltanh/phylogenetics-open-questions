import SubdivisionClosure.Main

namespace SubdivisionClosureChallenge
open SubdivisionClosure
open Filter Set
open scoped Topology

theorem stochastic_spectral (A : Kernel) (hA : A.Stochastic) :
    ∃ p t : ℝ, Admissible p t ∧ A = spectral p t := by
  exact SubdivisionClosure.stochastic_spectral A hA

theorem stationary_iff_spectral (p : ℝ) (A : Kernel) :
    Kernel.Stationary p A ↔ A = spectral p A.det := by
  exact SubdivisionClosure.stationary_iff_spectral p A

theorem spectral_power (p t : ℝ) (n : ℕ) :
    (spectral p t).power n = spectral p (t ^ n) := by
  exact SubdivisionClosure.spectral_power p t n

theorem matrix_power (A : Kernel) (n : ℕ) : (A.power n).matrix = A.matrix ^ n := by
  exact SubdivisionClosure.matrix_power A n

theorem geometric_grid {r t ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hε : 1 - r < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ |r ^ m - t| < ε := by
  exact SubdivisionClosure.geometric_grid hr0 hr1 ht0 ht1 hε

theorem signed_grid {r t ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ht0 : -1 ≤ t) (ht1 : t ≤ 1) (hε : 3 * (1 - r) < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ |(-r) ^ m - t| < ε := by
  exact SubdivisionClosure.signed_grid hr0 hr1 ht0 ht1 hε

theorem nonzero_power_limit {u : ℕ → ℝ} {m : ℕ → ℕ} {lam t : ℝ}
    (hu : Tendsto u atTop (𝓝 lam))
    (hv : Tendsto (fun n => u n ^ m n) atTop (𝓝 t))
    (hm : ∀ n, 1 ≤ m n) (hlam : |lam| < 1) (ht : t ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ t = lam ^ k := by
  exact SubdivisionClosure.nonzero_power_limit hu hv hm hlam ht

theorem subdivision_approx_iff {E : Type*} (M : E → Kernel)
    (hM : ∀ e, (M e).Stochastic) : Approximable M ↔ Classified M := by
  exact SubdivisionClosure.subdivision_approx_iff M hM

theorem nonnegative_approx_iff {E : Type*} (M : E → Kernel)
    (hM : ∀ e, (M e).Stochastic) (hdet : ∀ e, 0 ≤ (M e).det) :
    Approximable M ↔ ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      ∀ e, M e = spectral p (M e).det := by
  exact SubdivisionClosure.nonnegative_approx_iff M hM hdet

theorem commuting_obstruction :
    (∀ e i j, 0 < (obstruction e).entry i j) ∧
    (obstruction false).mul (obstruction true) = (obstruction true).mul (obstruction false) ∧
    ¬Approximable obstruction := by
  exact SubdivisionClosure.commuting_obstruction

theorem subdividedMarginal_eq_joint {n : ℕ} (T : Tree n) (A : Kernel)
    (m : Fin n → ℕ) (ρ : Bool → ℝ) :
    subdividedMarginal T A m ρ = joint T (fun e => A.power (m e)) ρ := by
  exact SubdivisionClosure.subdividedMarginal_eq_joint T A m ρ

theorem joint_tv_le {n : ℕ} (T : Tree n) (M N : Fin n → Kernel) (ρ : Bool → ℝ)
    (hM : ∀ e, (M e).Stochastic) (hN : ∀ e, (N e).Stochastic) (hρ : RootLaw ρ)
    (δ : Fin n → ℝ) (hδ : ∀ e, |(M e).a - (N e).a| ≤ δ e ∧
      |(M e).b - (N e).b| ≤ δ e) :
    totalVariation (joint T M ρ) (joint T N ρ) ≤ ∑ e, δ e := by
  exact SubdivisionClosure.joint_tv_le T M N ρ hM hN hρ δ hδ

theorem marginal_tv_le {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (P Q : X → ℝ) :
    totalVariation (marginal f P) (marginal f Q) ≤ totalVariation P Q := by
  exact SubdivisionClosure.marginal_tv_le f P Q

theorem pairMass_formula {n : ℕ} (T : Tree n) (M : Fin n → Kernel) (ρ : Bool → ℝ) :
    ∀ e i j, pairMass T M ρ e i j = parentMass T M ρ e i * (M e).entry i j := by
  exact SubdivisionClosure.pairMass_formula T M ρ

theorem conditional_entry_error {n : ℕ} (T : Tree n) (M N : Fin n → Kernel)
    (ρ : Bool → ℝ) (hN : ∀ e, (N e).Stochastic) (e : Fin n) (i j : Bool)
    {γ : ℝ} (hγ : 0 < γ) (hmass : γ ≤ parentMass T M ρ e i) :
    γ * |(M e).entry i j - (N e).entry i j| ≤
      4 * totalVariation (joint T M ρ) (joint T N ρ) := by
  exact SubdivisionClosure.conditional_entry_error T M N ρ hN e i j hγ hmass

theorem nondegenerate_iff {n : ℕ} (T : Tree n) (M : Fin n → Kernel) (ρ : Bool → ℝ) :
    Nondegenerate T M ρ ↔ ∀ e i, 0 < parentMass T M ρ e i := by
  exact SubdivisionClosure.nondegenerate_iff T M ρ

theorem distribution_approx_iff {n : ℕ} (T : Tree n) (M : Fin n → Kernel)
    (ρ : Bool → ℝ) (hM : ∀ e, (M e).Stochastic) (hρ : RootLaw ρ)
    (hnd : Nondegenerate T M ρ) :
    DistributionApproximable T M ρ ↔ Classified M := by
  exact SubdivisionClosure.distribution_approx_iff T M ρ hM hρ hnd

theorem star_obstruction :
    (∀ h, 0 < joint star starKernels uniformRoot h) ∧
    ¬DistributionApproximable star starKernels uniformRoot := by
  exact SubdivisionClosure.star_obstruction

end SubdivisionClosureChallenge
