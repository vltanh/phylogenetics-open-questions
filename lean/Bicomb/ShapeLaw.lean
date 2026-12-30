module

public import Bicomb.ShapeOrbit

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

private theorem comb_expectation {p : Law} (hp : ProbabilityLaw p) {x : Labels}
    (hx : x.Nonempty) :
    expect p x (fun h => if branching x h then 0 else 1) = 1 - bMass p x := by
  conv_rhs => rw [← (hp x hx).2.2, bMass, mass, mass, ← Finset.sum_sub_distrib]
  unfold expect
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hb : branching x h <;> simp [hb]

private theorem orbit_le {p q : Law} (hp : ProbabilityLaw p)
    (hep : Exchangeable p) (heq : Exchangeable q) (hsq : BicombSupport q)
    {x : Labels} (hx : x.Nonempty) {h : Hierarchy} (hm : h ∈ x.powerset.powerset)
    (f : Hierarchy → ℝ) (hn : ∀ g, 0 ≤ f g) (hf : 0 < f h)
    (horbit : ∀ g l r, Represents x g l r → 0 < f g →
      ∃ σ : Equiv.Perm ℕ, x.image σ = x ∧ h.image (Finset.image σ) = g)
    (hs : expect p x f = expect q x f) : p x h ≤ q x h := by
  by_contra! hgt
  apply ne_of_gt _ hs
  refine Finset.sum_lt_sum ?_ ⟨h, hm, mul_lt_mul_of_pos_right hgt hf⟩
  intro g _
  rcases (hn g).eq_or_lt with hg | hg
  · rw [← hg, mul_zero, mul_zero]
  apply mul_le_mul_of_nonneg_right _ hg.le
  by_cases hz : q x g = 0
  · rw [hz]
    exact (hp x hx).1 g
  obtain ⟨l, r, hr⟩ := (history_iff_represents x g).mp (hsq x hx g hz)
  obtain ⟨σ, H, H'⟩ := horbit g l r hr hg
  have h₁ := hep x hx h σ
  have h₂ := heq x hx h σ
  rw [H, H'] at h₁ h₂
  rw [h₁, h₂]
  exact hgt.le

private theorem point_le {p q : Law} (hp : ProbabilityLaw p) (hq : ProbabilityLaw q)
    (hep : Exchangeable p) (heq : Exchangeable q) (hsp : BicombSupport p)
    (hsq : BicombSupport q) {x : Labels} (hx : x.Nonempty)
    (hb : bMass p x = bMass q x) (hs : ∀ i, sideMass p x i = sideMass q x i)
    (h : Hierarchy) : p x h ≤ q x h := by
  by_cases hz : p x h = 0
  · rw [hz]
    exact (hq x hx).1 h
  obtain ⟨l, r, hh⟩ := (history_iff_represents x h).mp (hsp x hx h hz)
  by_cases hbr : branching x h
  · refine orbit_le hp hep heq hsq hx hh.subset (sides l.length x)
      (fun g => by unfold sides; positivity) ?_ (fun _ _ _ hg => hh.arm_orbit hg) (hs _)
    rw [sides_eq hh, ite_eq_left ((branching_iff hh).mp hbr), ite_eq_left rfl]
    split <;> norm_num
  · refine orbit_le hp hep heq hsq hx hh.subset (fun g => if branching x g then 0 else 1)
      (fun _ => by split <;> norm_num) (by simp [hbr]) ?_ ?_
    · intro g u v hg hf
      exact hh.one_orbit hg hx hbr (by intro hbg; simp [hbg] at hf)
    · rw [comb_expectation hp hx, comb_expectation hq hx, hb]

/-- Exchangeability distributes the mass of each bicomb shape uniformly over its labellings. -/
theorem law_ext_at {p q : Law} (hp : ProbabilityLaw p) (hq : ProbabilityLaw q)
    (hep : Exchangeable p) (heq : Exchangeable q) (hsp : BicombSupport p)
    (hsq : BicombSupport q) {x : Labels} (hx : x.Nonempty)
    (hb : bMass p x = bMass q x) (hs : ∀ i, sideMass p x i = sideMass q x i) :
    ∀ h, p x h = q x h := by
  intro h
  exact le_antisymm (point_le hp hq hep heq hsp hsq hx hb hs h)
    (point_le hq hp heq hep hsq hsp hx hb.symm (fun i => (hs i).symm) h)

/-- Root statistics at every sample size determine an exchangeable bicomb law. -/
theorem law_ext {p q : Law} (hp : ProbabilityLaw p) (hq : ProbabilityLaw q)
    (hep : Exchangeable p) (heq : Exchangeable q) (hsp : BicombSupport p)
    (hsq : BicombSupport q) (hb : ∀ x : Labels, x.Nonempty → bMass p x = bMass q x)
    (hs : ∀ x : Labels, x.Nonempty → ∀ i, sideMass p x i = sideMass q x i) : SameFamily p q := by
  intro x hx h
  exact law_ext_at hp hq hep heq hsp hsq hx (hb x hx) (hs x hx) h

end Bicomb
