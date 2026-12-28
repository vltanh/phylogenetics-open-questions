module
public import SideSTAR.Six
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SideSTAR
open Finset
open scoped Classical

open MeasureTheory Filter ProbabilityTheory
open scoped Topology MeasureTheory ProbabilityTheory Function

theorem available {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : ℕ → Ω → ℝ) (ix : Integrable (X 0) μ) (iy : Integrable (Y 0) μ)
    (dx : Pairwise ((· ⟂ᵢ[μ] ·) on X)) (dy : Pairwise ((· ⟂ᵢ[μ] ·) on Y))
    (lx : ∀ i, IdentDistrib (X i) (X 0) μ μ) (ly : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (pos : 0 < μ[Y 0]) :
    ∀ᵐ ω ∂μ, (∀ᶠ n in atTop, 0 < sampleAvg (fun i => Y i ω) n) ∧
      Tendsto (fun n => sampleAvg (fun i => X i ω) n / sampleAvg (fun i => Y i ω) n)
        atTop (𝓝 (μ[X 0] / μ[Y 0])) := by
  filter_upwards [strong_law_ae X ix dx lx, strong_law_ae Y iy dy ly] with ω hx hy
  exact ⟨hy.eventually (lt_mem_nhds pos), hx.div hy pos.ne'⟩

theorem strictLimit (u v : ℕ → ℝ) (a b : ℝ) (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 b)) (lt : a < b) :
    ∀ᶠ n in atTop, u n < v n := by
  exact hu.eventually_lt hv lt

theorem falseTree (p : ℝ) (hp : 0 < p) (hi : p < 1) :
    let x := expect p usual 1
    let y := expect p usual 2
    let d := ((x+y)+(x+x+x)+(x+x+x))/3
    0 < ac x ∧ ac x < ab x y ∧ ab x y < d ∧ d < 2+3*p := by
  obtain ⟨eq, h, pos, _⟩ := standardGap p hp hi
  rw [survival p 2] at h
  dsimp only
  rw [eq, survival p 2]
  rw [eq] at h
  refine ⟨?_, by linarith, ?_, ?_⟩
  · unfold ac
    linarith
  · unfold ab
    linarith
  nlinarith [sq_nonneg (1-p)]

end SideSTAR
