module

public import LocusQuartets.GrowthInputs

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Focal

open Rates Root

variable {p : Rates} {agg : Bool} {g : Curve} {u : Extension} {k : ℕ} (v : Joined p agg g u k)

theorem Joined.reuse_mass : v.d.onEvent Step.reuse 1 = reused p u k := by
  have h := v.old 1
  rw [Menu.one,mul_one] at h
  exact h

theorem Joined.outside_mass : v.d.onEvent (fun x => !x.reuse) 1 = 1-reused p u k := by
  have h := v.d.split Step.reuse 1
  rw [v.reuse_mass,Draw.run_const v.d 1 1 (fun _ => rfl)] at h
  linarith

theorem Joined.clock_mass :
    v.d.onEvent (fun r => r.reuse && !r.quiet) 1 =
      reused p u k * (1-Real.exp (-p.pairClock k*u.d)) := by
  have h := v.d.partition Step.reuse Step.quiet 1
  have he : v.d.onEvent (fun r => r.reuse && r.quiet) 1 =
      Real.exp (-p.pairClock k*u.d) * reused p u k := by
    have ha := v.unchanged 1
    rw [Menu.one,mul_one] at ha
    exact ha
  rw [v.reuse_mass,he] at h
  linarith

theorem Joined.unexposed :
    ∃ (b : Menu k) (s c : Menu 1), ∀ f,
      v.d.onEvent (fun x => !x.reuse) (fun x => f x.longer.diff) =
        (1-reused p u k) * (if k = 1 then p.additional u agg s c f else b.run f) := by
  by_cases h : k = 1
  · obtain ⟨a,e,ha⟩ := v.sole h
    obtain ⟨s,c,hs⟩ := upper_projection u agg a e
    exact ⟨Classical.choice (Menu.inhabited k),s,c,fun f => by
      rw [ite_eq_left h,ha,v.outside_mass,hs]⟩
  obtain ⟨b,hb⟩ := v.d.conditional (fun x => !x.reuse) Step.longer
  exact ⟨b,Classical.choice (Menu.inhabited 1),Classical.choice (Menu.inhabited 1),fun f => by
    rw [ite_eq_right h,hb,v.outside_mass]⟩

include v in
theorem Joined.law :
    ∃ (merge new : Menu k) (silent clock : Menu 1), ∀ f,
      p.mass u.t (u.a + u.d) k * (g u.t (u.a + u.d) k).run f =
        p.carried u k * guardClock (p.pairClock k) u.d
          ((g u.t u.a k).run f) (merge.run f) +
        p.fresh u k * (if k = 1 then p.additional u agg silent clock f else new.run f) := by
  obtain ⟨a,ha⟩ := v.d.conditional (fun r => r.reuse && !r.quiet) Step.longer
  obtain ⟨b,s,c,hb⟩ := v.unexposed
  refine ⟨a,b,s,c,fun f => ?_⟩
  rw [← v.data,← v.d.split Step.reuse,← v.d.partition Step.reuse Step.quiet,
    v.unchanged,ha,hb,v.clock_mass,← new_mass,← reused_mass,guardClock]
  ring

/-- On a star of blocks, swap the two singleton species simultaneously
in the scored sample and in every latent random variable. -/
structure Reflection (b : Menu k) where
  d : Draw (Report k)
  test : ∀ f, b.run f = d.run fun x => f x.diff
  swap : Equiv.Perm (Fin d.n)
  mass : ∀ i, d.mass (swap i) = d.mass i
  left : ∀ i, (d.value (swap i)).xy = (d.value i).xz
  right : ∀ i, (d.value (swap i)).xz = (d.value i).xy

variable {b : Menu k}

theorem Reflection.symmetric (r : Reflection b) (f : ℝ → ℝ) :
    b.run f = b.run (fun x => f (-x)) := by
  rw [r.test,r.test,Draw.run,Draw.run,← Equiv.sum_comp r.swap]
  simp only [Report.diff,r.mass,r.left,r.right,neg_sub]

/-- Inputs from a family on each tree and coupled histories for each
extension. The no-proposal law samples two resolving populations. -/
structure Paired (p : Rates) (agg : Bool) (g : Curve) where
  base : ∀ t s, 0 < t → 0 ≤ s → s ≤ t → ∃ a : Survey, ∀ f,
    (g t s 0).run f = a.plainTest agg true (p.coal*s) .xy f
  joint : ∀ (u : Extension) (k : ℕ), 1 ≤ k → Joined p agg g u k

variable (h : Paired p agg g)

include h in
theorem Paired.extendsLaw : p.Extends agg g := by
  refine ⟨?_,fun u k hk => (h.joint u k hk).law⟩
  intro t s ht hs hst f
  obtain ⟨a,ha⟩ := h.base t s ht hs hst
  rw [ha,a.plain_eq agg true p.coal_pos hs]
  rfl

include h in
theorem Paired.other (hh : ∀ t, 0 < t → ∀ k, Reflection (g t 0 k)) :
    Six.Other p agg g :=
  ⟨h.extendsLaw,fun t ht k f => (hh t ht k).symmetric f⟩

include h in
theorem Paired.calibrated
    (hh : ∀ t, 0 < t → ∃ a : Survey, ∃ e : Layout p, ∀ k f,
      p.mass t (2*t^3) k * (g t (2*t^3) k).run f =
        a.run e agg t (.transversal ⟨true,false,true,false⟩ .xy) f k) :
    p.Calibrated agg g := by
  refine ⟨h.extendsLaw,fun t ht => ?_⟩
  obtain ⟨a,e,ha⟩ := hh t ht
  obtain ⟨d,hd⟩ := a.project e agg t ht
  exact ⟨d,fun k f => (ha k f).trans (hd _ _ _)⟩

end LocusQuartets.Focal
