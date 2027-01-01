module

public import NNISPRGap.Main

@[expose] public noncomputable section

open NNISPRGap

namespace NNISPRGapChallenge

open scoped Classical
open MeasureTheory

theorem five_leaf_trap :
    validCore trap ∧ validCore mode ∧
    coreScore trap = 11 ∧ coreScore mode = 10 ∧ leafSPR trap mode ∧
    (∀ T, validCore T → T ≠ mode → coreScore mode < coreScore T) ∧
    (∀ U, validCore U → coreNNI trap U → 12 ≤ coreScore U) := by
  exact @NNISPRGap.five_leaf_trap

theorem five_leaf_two_step_descent (T : Core) (h : validCore T) (hT : T ≠ mode) :
    (leafSPR T mode ∧ coreScore mode < coreScore T) ∨
      (validCore bridge ∧ leafSPR T bridge ∧ leafSPR bridge mode ∧
        coreScore mode < coreScore bridge ∧ coreScore bridge < coreScore T) := by
  exact @NNISPRGap.five_leaf_two_step_descent T h hT

theorem slow {Ω : Type} [Fintype Ω] [DecidableEq Ω] {n : ℕ} {w : Distribution Ω}
    {P : Kernel Ω} {u z : Ω} {B : Finset Ω} {g : ℝ}
    (hw : ∀ x, 0 < w x) (hP : stochastic P) (hs : stationary P (normalized w))
    (hu : u ∉ B) (hb : B.card ≤ 2*n)
    (hl : ∀ y, y ≠ u → y ∉ B → P u y = 0)
    (hn : ∀ y ∈ B, Real.log (w y) + g ≤ Real.log (w u))
    (hz : Real.log (w u) + g ≤ Real.log (w z)) (t : ℕ) :
    1 - (2 * (n:ℝ) * t + 1) * Real.exp (-g) ≤ tv (run P u t) (normalized w) := by
  exact @NNISPRGap.slow Ω _ _ n w P u z B g hw hP hs hu hb hl hn hz t

theorem average_mixes {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {P : Kernel Ω} {π : Distribution Ω} {V : Ω → ℝ} {z : Ω} {a h L : ℝ}
    (hP : stochastic P) (hπ : pmf π) (hs : stationary P π)
    (hv : ∀ x, 0 ≤ V x ∧ V x ≤ L) (hh : 0 < h) (hd : drift P V z a h)
    (t : ℕ) (ht : 0 < t) (hc : L + 2*a*t ≤ (t:ℝ)*h/8) (x : Ω) :
    tv (run P x t) π ≤ 1/8 := by
  exact @NNISPRGap.average_mixes Ω _ _ P π V z a h L hP hπ hs hv hh hd t ht hc x

theorem heat_chain {Ω : Type} [Fintype Ω] {n : ℕ}
    {w : Distribution Ω} {k : Finset Ω → ℝ}
    (hw : ∀ x, 0 < w x) (hk : blocks n k) :
    stochastic (heat w k) ∧ stationary (heat w k) (normalized w) := by
  exact @NNISPRGap.heat_chain Ω _ n w k hw hk

theorem log_drift {Ω : Type} [Fintype Ω] [DecidableEq Ω] {n : ℕ}
    {w : Distribution Ω} {k : Finset Ω → ℝ} {z : Ω} {g : ℝ}
    (hn : 0 < n) (hw : ∀ x, 0 < w x) (hk : blocks n k) (hg : 0 < g)
    (hi : improves w z k g) :
    (∀ x, 0 ≤ potential w z x) ∧
      drift (heat w k) (potential w z) z (2*n) (g / (4*n)) := by
  exact @NNISPRGap.log_drift Ω _ _ n w k z g hn hw hk hg hi

theorem fast {Ω : Type} [Fintype Ω] [DecidableEq Ω] {n D : ℕ}
    {w : Distribution Ω} {k : Finset Ω → ℝ} {z : Ω} {g : ℝ}
    (hn : 0 < n) (hD : 0 < D) (hw : ∀ x, 0 < w x)
    (hk : blocks n k) (hg : 256 * (n:ℝ)^2 ≤ g)
    (hi : improves w z k g) (hr : ∀ x, potential w z x ≤ D * (n:ℝ)^2 * g) :
    stochastic (heat w k) ∧ stationary (heat w k) (normalized w) ∧
    ∀ x, tv (run (heat w k) x (64*D*n^3)) (normalized w) ≤ 1/8 := by
  exact @NNISPRGap.fast Ω _ _ n D w k z g hn hD hw hk hg hi hr

theorem reads_word {E I : Type} [Fintype E] {s : E → I → Bool}
    (hs : ∀ e, ∃ i, s e i = true) : reads (word s) := by
  exact @NNISPRGap.reads_word E I _ s hs

theorem edge_bound {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} (hf : reads f) (x : X) (i : E) :
    site f a x ≤ 1 - a i := by
  exact @NNISPRGap.edge_bound E X _ a ha f hf x i

theorem many_changes {E : Type} [Fintype E] {a : E → ℝ} (ha : legal a) :
    (∑ z, if 2 ≤ (flips z).card then massAt a z else 0) ≤ total a ^ 2 := by
  exact @NNISPRGap.many_changes E _ a ha

theorem site_law {E X : Type} [Fintype E] [Fintype X] {a : E → ℝ} (ha : legal a)
    (f : Report E X) : pmf (site f a) := by
  exact @NNISPRGap.site_law E X _ _ a ha f

theorem compare_site {E X : Type} [Fintype E] {a b : E → ℝ} (ha : legal a)
    (f : Report E X) (x : X) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ e c, r * change (a e) c ≤ change (b e) c) :
    r ^ Fintype.card E * site f a x ≤ site f b x := by
  exact @NNISPRGap.compare_site E X _ a b ha f x r hr h

end NNISPRGapChallenge
