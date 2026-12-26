import CachedRatchet.Model

open CachedRatchet
open scoped BigOperators

namespace CachedRatchetChallenge

theorem transport {m k : ℕ} (x w u : SiteVector m)
    (v : Fin k → SiteVector m) (upper coeff : Fin k → ℚ)
    (hx : FeasibleVector x u v upper) (hc : FeasibleCoeff w v coeff) :
    dot w x ≤ certificate w u v upper coeff := by
  sorry

theorem sharp_transport {m k : ℕ} (w u : SiteVector m)
    (v : Fin k → SiteVector m) (upper : Fin k → ℚ)
    (hw : ∀ i, 0 ≤ w i) (hfeas : ∃ x, FeasibleVector x u v upper) :
    ∃ x coeff, FeasibleVector x u v upper ∧ FeasibleCoeff w v coeff ∧
      dot w x = certificate w u v upper coeff ∧
      (∀ y, FeasibleVector y u v upper → dot w y ≤ dot w x) ∧
      (∀ c, FeasibleCoeff w v c → certificate w u v upper coeff ≤ certificate w u v upper c) := by
  sorry

theorem power_certificate {m k : ℕ} (p u : SiteVector m)
    (old : Fin k → Fin m → ℕ) (upper : Fin k → ℚ)
    (w r : Fin m → ℕ) (counts : Fin k → ℕ) (d : ℕ)
    (hd : 0 < d) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ u i)
    (hold : ∀ j, scoreProduct (old j) p ≤ upper j)
    (hdot : ∀ i, d * w i = (∑ j, counts j * old j i) + r i) :
    scoreProduct w p ^ d ≤
      (∏ j, upper j ^ counts j) * scoreProduct r u := by
  sorry

theorem cfn_affine {m n : ℕ} (edges : Fin m → Fin n × Fin n)
    (observed : Fin n → Option Bool) : CoordinateAffine (cfnPattern edges observed) := by
  sorry

theorem corner_maximum {m : ℕ} (f : SiteVector m → ℚ) (lo hi : SiteVector m)
    (hinterval : ∀ i, lo i ≤ hi i) (hf : CoordinateAffine f) :
    ∃ p, IsCorner lo hi p ∧ ∀ q, InBox lo hi q → f q ≤ f p := by
  sorry

theorem skip_preserves_winner {T : Type} (score upper : T → ℚ)
    (priority : T → ℕ) (choices kept : Set T) (start winner : T)
    (hsubset : kept ⊆ choices) (hwin : Winner score priority kept start winner)
    (hub : ∀ t ∈ choices, score t ≤ upper t)
    (hskip : ∀ t ∈ choices, t ∉ kept →
      (t ≠ start ∧ upper t ≤ score start) ∨
        rankLE (upper t) (score winner) (priority t) (priority winner)) :
    Winner score priority choices start winner := by
  sorry

theorem phase_suffix_reuse {T : Type} (step : T → T) (t : T) (a b : ℕ) :
    phase step (a + b) t = phase step b (phase step a t) := by
  sorry

theorem same_ratchet_phases {W T : Type} (step screened : W → T → T)
    (plan : ℕ → T → W × ℕ) (t : T) (rounds : ℕ)
    (hsame : ∀ w x, screened w x = step w x) :
    phases screened plan rounds t = phases step plan rounds t := by
  sorry

end CachedRatchetChallenge
