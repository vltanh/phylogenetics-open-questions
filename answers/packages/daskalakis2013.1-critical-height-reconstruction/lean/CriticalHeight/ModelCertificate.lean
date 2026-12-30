import CriticalHeight.DiscreteMain
import CriticalHeight.RetainedMoments

noncomputable section
open scoped BigOperators Classical

namespace CriticalHeight

theorem projected_retained_moments {Ω α I : Type*}
    [Fintype Ω] [Fintype α] [Fintype I]
    (state : Law Ω) (π : Law α) (left right : α → Law α)
    (w : α → ℝ) (qa qb κ C B L : ℝ)
    (hstationaryA : ∀ b, (∑ a, π.weight a * (left a).weight b) = π.weight b)
    (hstationaryB : ∀ b, (∑ a, π.weight a * (right a).weight b) = π.weight b)
    (heigenA : ∀ a, mean (left a) w = qa * w a)
    (heigenB : ∀ a, mean (right a) w = qb * w a)
    (hmean : mean π w = 0) (hsecond : mean π (fun a => w a ^ 2) = 1)
    (hfourth : mean π (fun a => w a ^ 4) = κ)
    (paired : I → List Bool) (hlen : ∀ i, ((paired i).length : ℝ) = L)
    (read : Ω → ∀ i, TensorSpace (α × α) (paired i).length)
    (hprojection : Law.map state read = retainedObservedLaw π left right paired)
    (hB : 0 < B) (hcard : (Fintype.card I : ℝ) = B)
    (hL : 1 ≤ L) (hκ : κ ≤ C) (hC : 3 ≤ C) :
    mean state (fun z => retainedObservedEstimate w paired B L (read z)) =
      retainedCenter paired (qa * qb) B L ∧
    moment2 state (fun z => retainedObservedEstimate w paired B L (read z))
      (retainedCenter paired (qa * qb) B L) ≤ C / B := by
  have hm := retained_observed_moments π left right w qa qb κ C B L
    hstationaryA hstationaryB heigenA heigenB hmean hsecond hfourth
    paired hlen hB hcard hL hκ hC
  rw [← hprojection] at hm
  constructor
  · simpa only [mean_map] using hm.1
  · simpa only [moment2, mean_map] using hm.2

/-!
This theorem closes the conditional-moment interface of the old certificate.
It does not hide the remaining model construction: `hprojection` is an explicit
equality of actual finite state laws, and `hsandwich` is an explicit deterministic
geometric condition. Distinct leaf pairs may have arbitrary dependence.
-/

theorem marked_reconstruction_certificate
    {Η V E W P I α : Type*} {Ξ : Η → Type*}
    [∀ h, Fintype (Ξ h)] [Fintype V] [Fintype E] [Fintype W]
    [Fintype P] [Fintype I] [Fintype α]
    (p : DiscreteLaw Η) (state : ∀ h, Law (Ξ h)) (π : Law α)
    (left right : P → α → Law α) (w : α → ℝ)
    (qa qb survival : P → ℝ)
    (Z : V → Η → ℝ) (zm : V → ℝ)
    (F : E → Η → ℝ) (fm target : E → ℝ)
    (N : W → Η → ℝ) (nm : W → ℝ)
    (inside outside : P → I → W)
    (paired : Η → P → I → List Bool)
    (read : ∀ h j, Ξ h → ∀ i, TensorSpace (α × α) (paired h j i).length)
    (n B L D H R C s κ : ℝ)
    (hn : 0 ≤ n) (hB : 0 < B) (hL : 1 ≤ L) (hD : 0 ≤ D)
    (hH : 0 < H) (hDH : 2 * D ≤ H) (hR : 0 < R)
    (hC : 3 ≤ C) (hs : 0 < s) (hκ : κ ≤ C)
    (hVcard : (Fintype.card V : ℝ) ≤ 2 * n)
    (hEcard : (Fintype.card E : ℝ) ≤ 16 * n ^ 2 * B)
    (hWcard : (Fintype.card W : ℝ) ≤ 2 * n ^ 2 * B)
    (hPcard : (Fintype.card P : ℝ) ≤ n ^ 2)
    (hIcard : (Fintype.card I : ℝ) = B)
    (hzm : ∀ v, 8 * B * L ≤ zm v)
    (hzv : ∀ v, discreteMomentBound p (Z v) (zm v) (18 * B * L * D))
    (hfm : ∀ e, |fm e - target e| ≤ D)
    (hfv : ∀ e, discreteMomentBound p (F e) (fm e) (8 * B * L * D))
    (hnv : ∀ a, discreteMomentBound p (N a) (nm a) (L / 2))
    (hstationaryA : ∀ j b, (∑ a, π.weight a * (left j a).weight b) = π.weight b)
    (hstationaryB : ∀ j b, (∑ a, π.weight a * (right j a).weight b) = π.weight b)
    (heigenA : ∀ j a, mean (left j a) w = qa j * w a)
    (heigenB : ∀ j a, mean (right j a) w = qb j * w a)
    (hmean : mean π w = 0) (hsecond : mean π (fun a => w a ^ 2) = 1)
    (hfourth : mean π (fun a => w a ^ 4) = κ)
    (hsurvival : ∀ j, 0 ≤ survival j ∧ survival j ≤ 1)
    (hcorr : ∀ j, 0 ≤ qa j * qb j ∧ qa j * qb j ≤ 1)
    (hlen : ∀ h j i, ((paired h j i).length : ℝ) = L)
    (hinside : ∀ j i, nm (inside j i) = (L - 2 * H) * survival j)
    (houtside : ∀ j i, nm (outside j i) = (L + 2 * H) * survival j)
    (hsandwich : ∀ h,
      (∀ v, 4 * B * L ≤ Z v h) →
      (∀ e, |F e h - target e| ≤ H) →
      ∀ j i, N (inside j i) h ≤ sharedCount (paired h j i) ∧
        (sharedCount (paired h j i) : ℝ) ≤ N (outside j i) h)
    (hprojection : ∀ h,
      (∀ v, 4 * B * L ≤ Z v h) →
      (∀ e, |F e h - target e| ≤ H) →
      ∀ j, Law.map (state h) (read h j) =
        retainedObservedLaw π (left j) (right j) (paired h j)) :
    discreteMixtureMass p state (fun h z =>
      (∃ v, Z v h < 4 * B * L) ∨
      (∃ j, bias L H R + s <
        |retainedObservedEstimate w (paired h j) B L (read h j z) -
          survival j * (qa j * qb j)|)) ≤ finiteRisk n B L D H R C s := by
  apply discrete_reconstruction_certificate p state Z zm F fm target N nm
    (fun h j z => retainedObservedEstimate w (paired h j) B L (read h j z))
    (fun h j => retainedCenter (paired h j) (qa j * qb j) B L)
    (fun j => survival j * (qa j * qb j)) n B L D H R C s
    hn hB (by linarith) hD hH hDH hR (by linarith) hs
    hVcard hEcard hWcard hPcard hzm hzv hfm hfv hnv
  · intro h hg0 hg1 hg2 j
    have hcount : ∀ i, |(sharedCount (paired h j i) : ℝ) - L * survival j| ≤ 2 * H + R := by
      intro i
      have hi := hg2 (inside j i)
      have ho := hg2 (outside j i)
      rw [hinside] at hi
      rw [houtside] at ho
      have hh := hsandwich h hg0 hg1 j i
      exact survival_deviation hh.1 hh.2 (hsurvival j).1 (hsurvival j).2
        (le_of_lt hH) hi ho
    exact average_bias (fun i => (sharedCount (paired h j i) : ℝ))
      B L (survival j) (qa j * qb j) (2 * H + R) hB (by linarith) hIcard
      (hcorr j).1 (hcorr j).2 (by positivity) hcount
  · intro h hg0 hg1 _ j
    exact (projected_retained_moments (state h) π (left j) (right j) w
      (qa j) (qb j) κ C B L (hstationaryA j) (hstationaryB j)
      (heigenA j) (heigenB j) hmean hsecond hfourth
      (paired h j) (hlen h j) (read h j) (hprojection h hg0 hg1 j)
      hB hIcard hL hκ hC).2

end CriticalHeight
