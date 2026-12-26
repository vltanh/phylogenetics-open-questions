module

public import HybridCutoff.TripletDefs

@[expose] public noncomputable section

open HybridCutoff Finset MeasureTheory Filter
open scoped Classical

namespace HybridCutoffProof

variable {d : ℕ}

/-- `lem:pool` Strict ordering of the transformed means by coupling. -/
lemma coupled_time {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (φ : Ω → ℝ → ℝ) (hφ : ∀ᵐ ω ∂μ, StrictMono (φ ω))
    (hx : Integrable (fun ω => φ ω (X ω)) μ) (hy : Integrable (fun ω => φ ω (Y ω)) μ)
    (hle : ∀ᵐ ω ∂μ, X ω ≤ Y ω) (hlt : 0 < μ {ω | X ω < Y ω}) :
    (∫ ω, φ ω (X ω) ∂μ) < ∫ ω, φ ω (Y ω) ∂μ := by
  have h : (fun ω => φ ω (X ω)) ≤ᵐ[μ] (fun ω => φ ω (Y ω)) := by
    filter_upwards [hφ,hle] with ω hp hw using hp.monotone hw
  refine lt_of_le_of_ne (integral_mono_ae hx hy h) ?_
  intro he
  have hae := (integral_eq_iff_of_ae_le hx hy h).mp he
  apply hlt.ne'
  have hs : ∀ᵐ ω ∂μ, ¬ X ω < Y ω := by
    filter_upwards [hae,hφ] with ω hω hp using fun hn => (hp hn).ne hω
  simpa only [not_not] using (ae_iff.mp hs)

/-- `lem:pool` Pooling conditional cherry and score moments. -/
lemma parental_pool (i j : Fin 3) (γ p q u v g l : ℝ) :
    (pool i j γ p q u v g l).moments =
      fun w k => γ * parental i p u g w k + (1-γ) * parental j q v l w k := by
  funext w k
  cases w <;> simp only [Routes.moments,pool,parental,Bool.false_eq_true,ite_true,ite_false] <;>
    split_ifs <;> ring

lemma pool_geometry {d : ℕ} (name : Fin 3 → Fin d) (h : Fin d)
    (i j : Fin 3) (γ p q u v g l : ℝ)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p) (hq : 0 < q)
    (hcase : i = j ∨
      (u = v ∧ ∀ k, k ≠ i → k ≠ j → name k = h) ∨
      (u < v ∧ name j = h)) :
    (pool i j γ p q u v g l).geometry name h :=
  ⟨mul_pos hγ.1 hp,mul_pos (sub_pos.mpr hγ.2) hq,hcase⟩

end HybridCutoffProof
