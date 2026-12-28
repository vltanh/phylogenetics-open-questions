module

public import RootBlob.ProcessPlan

@[expose] public section

noncomputable section

namespace RootBlob.Process

variable {E : Type*} [Fintype E]

variable {g d : Weights E} [DecidableEq E]

theorem exclusive_resolve {z : E} {K : Kernel E} {S : ℝ} (h : Good S K)
    (hg : IsProbability g) (hd : IsProbability d) (hz : g z = 0 ∨ d z = 0) :
    quartetForm K g g d d ≤ quartetForm (resolve z K) g g d d := by
  unfold quartetForm
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun r _ => ?_
  by_cases hc : g a * g b * d c * d r = 0
  · simp [hc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg
    (mul_nonneg (mul_nonneg (hg.1 _) (hg.1 _)) (hd.1 _)) (hd.1 _))
  have hu := (h.upper a b c r).trans (sub_le_self _ (by have := h.pos; positivity))
  rcases hz with hz | hz
  · have ha : a ≠ z := fun he => hc (by simp [he, hz])
    have hb : b ≠ z := fun he => hc (by simp [he, hz])
    by_cases hcd : c = z ∧ r = z
    · simpa [resolve, ha, hb, hcd] using hu
    · simp [resolve, ha, hb, hcd]
  · have h₁ : c ≠ z := fun he => hc (by simp [he, hz])
    have h₂ : r ≠ z := fun he => hc (by simp [he, hz])
    by_cases hab : a = z ∧ b = z
    · simpa [resolve, h₁, h₂, hab] using hu
    · simp [resolve, h₁, h₂, hab]

theorem exclusive_wait {z : E} {K : Kernel E} {S : ℝ} (h : Good S K)
    (hg : IsProbability g) (hd : IsProbability d) (hz : g z = 0 ∨ d z = 0)
    {s : ℝ} (hs : s ≤ 1) :
    quartetForm K g g d d ≤ quartetForm (waitIn z s K) g g d d := by
  rw [form_wait]
  linarith [mul_le_mul_of_nonneg_left (exclusive_resolve h hg hd hz) (sub_nonneg.mpr hs)]

namespace Plan

omit [DecidableEq E] in
theorem prob_exit (p : Plan E) (hg : IsProbability g) : IsProbability (p.exitLaw g) := by
  induction p generalizing g with
  | root => exact hg
  | wait _ _ _ _ ih => exact ih hg
  | move _ hM _ ih => exact ih (prob_push hM hg)

/-- `lem:funnel` Exclusive funnel coalescences can only favor the matching quartet. -/
theorem funnel (p q : Plan E) (hg : IsProbability g) (hd : IsProbability d)
    (he : p.Exclusive g d) :
    quartetForm q.run (p.exitLaw g) (p.exitLaw g) (p.exitLaw d) (p.exitLaw d) ≤
      quartetForm (p.append q).run g g d d := by
  induction p generalizing g d with
  | root => exact le_rfl
  | wait z t ht p ih =>
    exact (ih hg hd he.2).trans (exclusive_wait (p.append q).good hg hd he.1
      (Real.exp_le_one_iff.mpr (by linarith)))
  | move M hM p ih =>
    rw [append, run, route_form]
    exact ih (prob_push hM hg) (prob_push hM hd) he

end Plan

end RootBlob.Process
