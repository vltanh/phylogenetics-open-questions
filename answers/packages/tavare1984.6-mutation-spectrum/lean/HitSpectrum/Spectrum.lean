module
public import HitSpectrum.Resolver
@[expose] public noncomputable section
namespace HitSpectrum
open Finset Real Filter Topology
open scoped Classical Matrix

theorem pgf {S I : Type} [DecidableEq S] [Fintype S] [Fintype I] (Q : Matrix S S ℝ)
    (exit root : S → ℝ) (rank : S → ℕ)
    (down : ∀ i j, Q i j ≠ 0 → rank j < rank i)
    (a : S → I → ℝ) (z : I → ℝ) (r : ℝ)
    (rate : 0 ≤ r) (hz : ∀ i, z i ≤ 1) (ha : ∀ s i, 0 ≤ a s i)
    (ex : ∀ i, 0 < exit i) (f : S → ℝ)
    (law : ∀ s, (exit s + penalty a z r s) * f s = root s + ∑ j, Q s j * f j) :
    f = (operator Q exit (penalty a z r))⁻¹ *ᵥ root := by
  have b := admissible exit a z r rate hz ha ex
  funext i
  rw [resolver Q exit _ root rank down b (rank i+1) i (by omega)]
  exact unwind Q exit _ root rank down b f ((equation _ _ _ _ _).mpr law) _ i (by omega)

theorem two (θ z f : ℝ) (h : 0 ≤ θ) (hz : z ≤ 1) :
    (1+θ/2*(2*(1-z)))*f = 1 ↔ f = 1/(1+θ*(1-z)) := by
  have hp : 0 < 1+θ*(1-z) := by nlinarith [mul_nonneg h (sub_nonneg.mpr hz)]
  rw [eq_div_iff hp.ne',show θ/2*(2*(1-z)) = θ*(1-z) by ring,mul_comm]

end HitSpectrum
