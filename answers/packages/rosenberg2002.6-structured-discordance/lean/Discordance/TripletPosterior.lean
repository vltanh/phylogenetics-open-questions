module

public import Discordance.Recovery
public import Discordance.Causes

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace Discordance.Proof

/-- `thm:causes` The exact set of attribution vectors is the image of one interval. -/
theorem triplet_attribution {I : Type*} [Fintype I]
    (c a b u v t : ℝ) (hc : 0 < c) (ha : 0 < a) (hb : 0 ≤ b)
    (hv : 0 < v) (hg : a ≠ 2*b) (s : I → ℝ) (hs : ∀ i, 0 < s i)
    (hi : Function.Injective s) (hn : 5 ≤ Fintype.card I)
    (ht : 0 < t) (hd : tripletCurve c a b u v t < 1) (θ : Fin 4 → ℝ) :
    (∃ c' a' b' u' v' ρ : ℝ, 0 < c' ∧ 0 ≤ a' ∧ 0 ≤ b' ∧ calibration u' v' ρ ∧
      (∀ i, tripletCurve c a b u v (s i) = tripletCurve c' a' b' u' v' (s i)) ∧
      θ = causeLaw c' a' b' u' v' t ρ) ↔
    probLaw θ ∧ θ ∈ causeLaw c a b u v t '' Set.Icc (max 0 (max (1-3*u) ((3*u-1)/2))) (1-v) := by
  constructor
  · rintro ⟨c', a', b', u', v', ρ, hc', ha', hb', hk, h, rfl⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := triplet_recovery c a b u v c' a' b' u' v'
      hc ha hb hv.ne' hg hc' ha' hb' s hs hi hn h
    exact ⟨causes_law _ _ _ _ _ _ _ hc ha.le hb ht hk hd,
      ρ, ((calibration_range _ _ _).mp hk).2, rfl⟩
  · rintro ⟨_, ρ, hρ, rfl⟩
    exact ⟨c, a, b, u, v, ρ, hc, ha.le, hb,
      (calibration_range _ _ _).mpr ⟨hv.le, hρ⟩, fun _ => rfl, rfl⟩

end Discordance.Proof
