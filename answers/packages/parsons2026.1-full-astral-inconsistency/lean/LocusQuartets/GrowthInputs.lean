module

public import LocusQuartets.Process
public import LocusQuartets.Recovery

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets

namespace Draw

variable {α : Type} (d : Draw α)

theorem plus (f g : α → ℝ) : d.run (fun x => f x + g x) = d.run f + d.run g := by
  simp only [run,mul_add,Finset.sum_add_distrib]

def onEvent (E : α → Bool) (g : α → ℝ) := d.run fun x => if E x then g x else 0

theorem split (E : α → Bool) (f : α → ℝ) :
    d.onEvent E f + d.onEvent (fun x => !(E x)) f = d.run f := by
  rw [onEvent,onEvent,← plus]
  congr 1
  funext x
  cases E x <;> simp

theorem partition (E C : α → Bool) (f : α → ℝ) :
    d.onEvent (fun x => E x && C x) f + d.onEvent (fun x => E x && !(C x)) f =
      d.onEvent E f := by
  rw [onEvent,onEvent,onEvent,← plus]
  congr 1
  funext x
  cases E x <;> cases C x <;> simp

theorem replace (E : α → Bool) {f g : α → ℝ} (h : ∀ x, E x = true → f x = g x) :
    d.onEvent E f = d.onEvent E g := by
  unfold onEvent
  congr 1
  funext x
  split
  next he => exact h x he
  rfl

/-- The report on a subevent has a conditional distribution. -/
theorem conditional {k : ℕ} (E : α → Bool) (g : α → Report k) :
    ∃ u : Menu k, ∀ f, d.onEvent E (fun x => f (g x).diff) = d.onEvent E 1 * u.run f := by
  let w (i : Fin d.n) := if E (d.value i) then d.mass i else 0
  let z := ∑ i, w i
  have hw : ∀ i, 0 ≤ w i := by intro i; unfold w; split; exact d.nonneg _; exact le_rfl
  have hz : d.onEvent E 1 = z := by simp [onEvent,run,z,w]
  have eq (f : ℝ → ℝ) : d.onEvent E (fun x => f (g x).diff) =
      ∑ i, w i * f (g (d.value i)).diff := by simp [onEvent,run,w,ite_mul]
  by_cases h : z = 0
  · have he : ∀ i, w i = 0 :=
      fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).mp h i (Finset.mem_univ _)
    exact ⟨Classical.choice (Menu.inhabited k),fun f => by simp [eq,hz,h,he]⟩
  let a : Draw (Report k) :=
    ⟨d.n,g ∘ d.value,fun i => w i / z,fun i =>
      div_nonneg (hw i) (Finset.sum_nonneg fun j _ => hw j),
      by rw [← Finset.sum_div]; exact div_self h⟩
  refine ⟨a.menu Report.pure,fun f => ?_⟩
  rw [eq,hz,← Draw.report,run,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [a,Function.comp_def,← mul_assoc,mul_div_cancel₀ _ h]

end Draw

namespace Focal

open Rates Root

/-- Conditional probability of reusing all k proposal times when the
new interval precedes the old population. -/
def reused (p : Rates) (u : Extension) (k : ℕ) :=
  orderedMass p.rate (span u.t (u.a+u.d)) u.d k (span u.t (u.a+u.d))

theorem reused_mass (p : Rates) (u : Extension) (k : ℕ) :
    p.mass u.t (u.a+u.d) k * reused p u k = p.carried u k := by
  let H := span u.t u.a
  have h : span u.t (u.a+u.d) = H + u.d := by unfold H span; ring
  rw [mass,reused,proposal_window p.rate_pos u.total_pos,carried,mass]
  have he := proposal_window p.rate_pos u.span_pos k 0 H
  rw [orderedMass_full p.rate_pos u.span_pos,mul_one,mul_zero,Real.exp_zero] at he
  rw [he,h,mul_add p.rate H,Real.exp_add,show Real.exp (p.rate*H) *
    Real.exp (p.rate*u.d) - Real.exp (p.rate*u.d) =
      Real.exp (p.rate*u.d) * (Real.exp (p.rate*H) - 1) by ring,mul_pow,
    ← Real.exp_natCast_mul,← mul_assoc,← Real.exp_add,
    ← mul_assoc (Real.exp (-p.rate*u.d)),← Real.exp_add]
  unfold H
  congr 2
  ring

theorem new_mass (p : Rates) (u : Extension) (k : ℕ) :
    p.mass u.t (u.a+u.d) k * (1-reused p u k) = p.fresh u k := by
  rw [mul_sub,mul_one,reused_mass,fresh]

/-- Paired reports on a common random outcome, conditional on the count
on the longer tree. The first report is needed only on reuses. -/
structure Step (k : ℕ) where
  reuse : Bool
  quiet : Bool
  old : Report k
  longer : Report k

def upperDraw {p : Rates} (u : Extension) (agg : Bool) (a : Survey)
    (e : Layout p) (f : ℝ → ℝ) :=
  inspect p.clock (span u.t (u.a + u.d))
    (commonDraw e a.subtrees agg true true .xy f (residual a.upperRoots agg f))
    (a.singleUpper.run fun r => f r.diff)

theorem upper_projection {p : Rates} (u : Extension) (agg : Bool) (a : Survey)
    (e : Layout p) :
    ∃ silent clock, ∀ f, upperDraw u agg a e f = p.additional u agg silent clock f := by
  obtain ⟨m,hm⟩ := residual_cycle a.upperRoots agg
  refine ⟨m,a.singleUpper.menu Report.pure,fun f => ?_⟩
  rw [upperDraw,inspect_eq,commonDraw_eq,hm,Draw.report,additional]
  rfl

/-- Expose the clock on the new interval. Conditional on reusing
the locus history, this clock is independent of the old report.
If it has no tick the two reports agree pathwise. -/
structure Joined (p : Rates) (agg : Bool) (g : Curve) (u : Extension) (k : ℕ) where
  d : Draw (Step k)
  data : ∀ f, d.run (fun v => f v.longer.diff) = (g u.t (u.a+u.d) k).run f
  old : ∀ f, d.onEvent Step.reuse (fun v => f v.old.diff) =
    reused p u k * (g u.t u.a k).run f
  clock : ∀ f : ℝ → ℝ,
    d.onEvent (fun v => v.reuse && v.quiet) (fun v => f v.old.diff) =
      Real.exp (-(p.pairClock k * u.d)) * d.onEvent Step.reuse (fun v => f v.old.diff)
  agree : ∀ v : Step k, v ∈ Set.range d.value → v.reuse → v.quiet → v.longer = v.old
  sole : k = 1 → ∃ a : Survey, ∃ e : Layout p, ∀ f,
    d.onEvent (fun v => !v.reuse) (fun v => f v.longer.diff) =
      d.onEvent (fun v => !v.reuse) 1 * upperDraw u agg a e f

variable {p : Rates} {agg : Bool} {g : Curve} {u : Extension} {k : ℕ} (v : Joined p agg g u k)

theorem Joined.unchanged (f : ℝ → ℝ) :
    v.d.onEvent (fun r => r.reuse && r.quiet) (fun r => f r.longer.diff) =
      Real.exp (-p.pairClock k*u.d) * (reused p u k * (g u.t u.a k).run f) := by
  rw [neg_mul,← v.old,← v.clock]
  unfold Draw.onEvent Draw.run
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  split
  next h => rw [v.agree _ ⟨i,rfl⟩ (Bool.and_eq_true _ _ |>.mp h).1
    (Bool.and_eq_true _ _ |>.mp h).2]
  rfl

end Focal
end LocusQuartets
