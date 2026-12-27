module
public import PalmRadial.Model
public section

namespace PalmRadialDraft

theorem envelope_dominates_centered_kernel {T : Type*} [PseudoMetricSpace T]
    (x c star : T) (sigma power : ℝ) (hs : 0 < sigma) (hp : 0 < power) :
    RadialKernel sigma power (dist x c) ≤
      Envelope (dist star c) sigma power (dist star x) := by
  sorry

theorem rejection_density_identity (r a d sigma power : ℝ)
    (h : max (r - a) 0 ≤ d) (hs : 0 < sigma) (hp : 0 < power) :
    RadialKernel sigma power d / Envelope a sigma power r ≤ 1 ∧
      Envelope a sigma power r *
        (RadialKernel sigma power d / Envelope a sigma power r) =
      RadialKernel sigma power d := by
  sorry

theorem unrooted_coordinate_box {X : Type*} (d : X → X → ℝ)
    (hrange : ∀ a b c e, a ≠ b → c ≠ e → d a b - d c e ≤ 1) :
    (∀ i j k l, [i, j, k, l].Nodup →
      (d i k + d j l - (d i j + d k l)) / 2 ≤ 1) ∧
    (∀ i j k a b c, [i, j, k].Nodup → [a, b, c].Nodup →
      |(d i j + d i k - d j k) / 2 -
          (d a b + d a c - d b c) / 2| ≤ 3 / 2) := by
  sorry

end PalmRadialDraft
