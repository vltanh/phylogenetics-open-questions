module
public import PalmRadial.Model
import all PalmRadial.Model
public section

namespace PalmRadialDraft

private theorem kernel_antitone {r s sigma power : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    (hs : 0 < sigma) (hp : 0 ≤ power) :
    RadialKernel sigma power s ≤ RadialKernel sigma power r := by
  unfold RadialKernel
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact Real.rpow_le_rpow (div_nonneg hr hs.le) (div_le_div_of_nonneg_right hrs hs.le) hp

theorem envelope_dominates_centered_kernel {T : Type*} [PseudoMetricSpace T]
    (x c star : T) (sigma power : ℝ) (hs : 0 < sigma) (hp : 0 < power) :
    RadialKernel sigma power (dist x c) ≤
      Envelope (dist star c) sigma power (dist star x) := by
  unfold Envelope
  apply kernel_antitone (le_max_right _ _) _ hs hp.le
  apply max_le
  · have htriangle := dist_triangle star c x
    rw [dist_comm c x] at htriangle
    linarith
  · exact dist_nonneg

theorem rejection_density_identity (r a d sigma power : ℝ)
    (h : max (r - a) 0 ≤ d) (hs : 0 < sigma) (hp : 0 < power) :
    RadialKernel sigma power d / Envelope a sigma power r ≤ 1 ∧
      Envelope a sigma power r *
        (RadialKernel sigma power d / Envelope a sigma power r) =
      RadialKernel sigma power d := by
  have hdom : RadialKernel sigma power d ≤ Envelope a sigma power r :=
    kernel_antitone (le_max_right _ _) h hs hp.le
  have hpos : 0 < Envelope a sigma power r := Real.exp_pos _
  exact ⟨(div_le_one hpos).mpr hdom, by field_simp⟩

theorem unrooted_coordinate_box {X : Type*} (d : X → X → ℝ)
    (hrange : ∀ a b c e, a ≠ b → c ≠ e → d a b - d c e ≤ 1) :
    (∀ i j k l, [i, j, k, l].Nodup →
      (d i k + d j l - (d i j + d k l)) / 2 ≤ 1) ∧
    (∀ i j k a b c, [i, j, k].Nodup → [a, b, c].Nodup →
      |(d i j + d i k - d j k) / 2 -
          (d a b + d a c - d b c) / 2| ≤ 3 / 2) := by
  constructor
  · intro i j k l h
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      and_true] at h
    have h₁ := hrange i k i j (by tauto) (by tauto)
    have h₂ := hrange j l k l (by tauto) (by tauto)
    linarith
  · intro i j k a b c hi ha
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      and_true] at hi ha
    have h₁ := hrange i j a b (by tauto) (by tauto)
    have h₂ := hrange i k a c (by tauto) (by tauto)
    have h₃ := hrange b c j k (by tauto) (by tauto)
    have h₄ := hrange a b i j (by tauto) (by tauto)
    have h₅ := hrange a c i k (by tauto) (by tauto)
    have h₆ := hrange j k b c (by tauto) (by tauto)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end PalmRadialDraft
