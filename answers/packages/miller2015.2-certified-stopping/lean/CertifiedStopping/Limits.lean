import CertifiedStopping.Radius

namespace CertifiedStopping
open Filter Topology

/-- The deterministic limiting calculation used after the cited finite-input laws of large numbers. -/
theorem radius_tendsto_zero {g w : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun n => certificateRadius (g n) (w n)) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => w n ^ 2 + 2 * g n) atTop (𝓝 0) := by
    simpa using (hw.pow 2).add (hg.const_mul 2)
  have hs := hd.sqrt
  simpa [certificateRadius] using (hw.add hs).div_const 2

theorem risk_credit_radius_tendsto_zero {f l w : ℕ → ℝ} {v : ℝ}
    (hf : Tendsto f atTop (𝓝 v)) (hl : Tendsto l atTop (𝓝 v))
    (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun n => certificateRadius (f n - l n) (w n)) atTop (𝓝 0) := by
  exact radius_tendsto_zero (by simpa using hf.sub hl) hw

theorem eventual_tolerance {g w : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0))
    (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ n ≥ N, certificateRadius (g n) (w n) ≤ e := by
  have h := (radius_tendsto_zero hg hw).eventually (Iio_mem_nhds he)
  rcases Filter.eventually_atTop.1 h with ⟨N, hN⟩
  exact ⟨N, fun n hn => (hN n hn).le⟩

end CertifiedStopping
