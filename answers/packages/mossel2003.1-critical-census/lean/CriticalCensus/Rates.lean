module

public import CriticalCensus.Uniform

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

def mixedRate {d : ℕ} (L : Frame d) (a : ℝ) (Q : Fin (d+1) → Block d)
    (π : Vec (d+1)) (t : Vec d) : ℝ :=
  ∑ i, π i * rateForm L a (Q i) t

def listRate {d : ℕ} (L : Frame d) (a : ℝ) (Q : Fin (d+1) → Block d)
    (xs : Level (d+1)) (w : Vec d) : ℝ :=
  (xs.map (fun i => rateForm L a (Q i) w)).sum

def imbalance {q : ℕ} (π : Vec q) (s : ℝ) (xs : Level q) : ℝ :=
  ∑ i, |(counts xs i:ℝ)/s^2 - π i|

def envelope {d : ℕ} (c : ℝ) (t : Vec d) : ℝ :=
  (1 + ‖t‖^2 + ‖t‖^3) * Real.exp (-(c * ‖t‖^2))

theorem domain_bound {d : ℕ} {a : ℝ} (ha : 0 < a) {w : Vec d} (hw : inDomain a w) :
    ‖w‖ ≤ a := by
  have hle : ‖a⁻¹ • w‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_trans (by norm_num) (hw i).1,
      le_trans (hw i).2.le (by norm_num)⟩
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le), inv_mul_le_iff₀ ha, mul_one] at hle
  exact hle

theorem norm_rescale {d : ℕ} {s : ℝ} (hs : 0 < s) (t : Vec d) :
    ‖s⁻¹ • t‖ = ‖t‖ / s := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),div_eq_inv_mul]

end CriticalCensus
