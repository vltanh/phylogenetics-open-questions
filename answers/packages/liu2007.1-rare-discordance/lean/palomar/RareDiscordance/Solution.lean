import RareDiscordance.Model

open RareDiscordance

namespace RareDiscordanceChallenge

theorem mixture_dominance {m : ℕ} (p r : Law m) (eps : ℚ)
    (hp : IsLaw p) (hr : IsLaw r) (h : 0 ≤ eps ∧ eps ≤ 1) :
    Fits eps p r ↔ ∀ g, (1 - eps) * p g ≤ r g := by
  sorry

theorem least_affected_mass {m : ℕ} (p r : Law m) (cutoff : ℚ)
    (hp : IsLaw p) (hr : IsLaw r)
    (hmax : IsGreatest {e | ∃ g, 0 < p g ∧ e = 1 - r g / p g} cutoff) :
    IsLeast {eps | 0 ≤ eps ∧ eps ≤ 1 ∧ Fits eps p r} cutoff := by
  sorry

theorem overlap_threshold {m : ℕ} (p q : Law m) (eps : ℚ)
    (hp : IsLaw p) (hq : IsLaw q) (he : 0 ≤ eps ∧ eps < 1) :
    (∃ r : Law m, IsLaw r ∧ Fits eps p r ∧ Fits eps q r) ↔
      (1 - eps) * tv p q ≤ eps := by
  sorry

theorem event_separation {m : ℕ} (p q r s : Law m) (eps : ℚ)
    (hp : IsLaw p) (hq : IsLaw q) (he : 0 ≤ eps ∧ eps ≤ 1)
    (hr : Fits eps p r) (hs : Fits eps q s) :
    (1 - eps) * tv p q - eps ≤
      eventMass r (favored p q) - eventMass s (favored p q) := by
  sorry

theorem triple_minimum_distance (i j : Fin 3) (survivalBound : ℚ)
    (hij : i ≠ j) (hb : 0 ≤ survivalBound ∧ survivalBound ≤ 1) :
    IsLeast {d | ∃ x y, 0 ≤ x ∧ x ≤ survivalBound ∧
      0 ≤ y ∧ y ≤ survivalBound ∧ d = tv (tripleLaw i x) (tripleLaw j y)}
      (1 - survivalBound) := by
  sorry

theorem count_update_expansion {m : ℕ} (p : Law m) (eps : ℚ)
    (ls : List (Likelihood m)) (d : Counts m) :
    coefficients p eps ls d =
      ∑ z : Fin ls.length → Option (Fin m),
        if countFlags z = d then explicitWeight p eps ls z else 0 := by
  sorry

theorem integrated_count_expansion {m : ℕ} (p : Law m) (eps : ℚ)
    (ls : List (Likelihood m)) (a : Counts m) (b : ℕ) :
    boundedEvidence p eps ls a b =
      ∑ z : Fin ls.length → Option (Fin m),
        if total (countFlags z) ≤ b then
          explicitWeight p eps ls z * dirichletMoment a (countFlags z)
        else 0 := by
  sorry

theorem binomial_truncation {m : ℕ} (p : Law m) (eps : ℚ)
    (ls : List (Likelihood m)) (a : Counts m) (b : ℕ)
    (bound : Fin ls.length → ℚ) (hp : IsLaw p)
    (he : 0 ≤ eps ∧ eps ≤ 1) (ha : ∀ g, 0 < a g)
    (hbound : ∀ i, 0 ≤ bound i ∧ ∀ g, 0 ≤ ls.get i g ∧ ls.get i g ≤ bound i) :
    0 ≤ boundedEvidence p eps ls a ls.length - boundedEvidence p eps ls a b ∧
    boundedEvidence p eps ls a ls.length - boundedEvidence p eps ls a b ≤
      (∏ i, bound i) * binomialTail ls.length b eps := by
  sorry

end RareDiscordanceChallenge
