module

public import GTRQuarnets.Collision
public import GTRQuarnets.Routes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace GTRQuarnets

namespace F81

variable {X : Type} [Fintype X] [DecidableEq X] {d : ℕ}
  {pi : X → ℝ} {phi : Mode d → X → ℝ}

omit [DecidableEq X] in
theorem mode_mean (h : stationaryBasis pi phi) (i : Mode d) :
    avg pi (phi i) = if i = 0 then 1 else 0 := by
  simpa only [avg, h.2.2.1, mul_one] using h.2.2.2.1 i 0

theorem family_spectrum (h : stationaryBasis pi phi) (t : ℝ) :
    family pi t = GTRQuarnets.kernel pi phi ((rates d).edge t).val := by
  apply recover_kernel h
  intro i x
  rw [family, act, transition, step, mode_mean h]
  by_cases e : i = 0
  · subst i
    simp [h.2.2.1, Rates.edge, rates]
  · simp [Rates.edge, rates, e]

theorem rate_spectrum (h : stationaryBasis pi phi) :
    rateMatrix pi = GTRQuarnets.kernel pi phi (fun i => -((rates d).val i)) := by
  apply recover_kernel h
  intro i x
  have e : act (rateMatrix pi) (phi i) x = avg pi (phi i) - phi i x := by
    simp [act, rateMatrix, avg, sub_mul, Finset.sum_sub_distrib, ite_mul]
  rw [e, mode_mean h]
  by_cases e : i = 0
  · subst i
    simp [h.2.2.1, rates]
  · simp [rates, e]

theorem is_gtr (h : stationaryBasis pi phi) : Generator pi (family pi) d := by
  refine ⟨phi,rates d,h,?_,family_spectrum h⟩
  intro x y xy
  rw [← rate_spectrum h]
  simpa [rateMatrix, xy] using (h.1 y).le

end F81

theorem gtr_overlap {X : Type} [Fintype X] [DecidableEq X] {d : ℕ}
    {pi : X → ℝ} {phi : Mode d → X → ℝ} (h : stationaryBasis pi phi) :
    Generator pi (F81.family pi) d ∧
    (∃ u t b v : ℝ, 0 < u ∧ 0 < t ∧ 0 < b ∧ 0 < v ∧
      ∀ f g j : X → ℝ,
        F81.theta pi f g j (Real.exp (-u)) (Real.exp (-t)) =
          F81.triangle pi f g j (Real.exp (-b)) (Real.exp (-v))) := by
  obtain ⟨u,hu,eu⟩ := F81.length_of_attenuation (s := 1 / 7) (by norm_num) (by norm_num)
  obtain ⟨t,ht,et⟩ := F81.length_of_attenuation (s := 7 / 10) (by norm_num) (by norm_num)
  obtain ⟨b,hb,eb⟩ := F81.length_of_attenuation (s := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨v,hv,ev⟩ := F81.length_of_attenuation (s := 4 / 25) (by norm_num) (by norm_num)
  refine ⟨F81.is_gtr h,u,t,b,v,hu,ht,hb,hv,?_⟩
  intro f g j
  rw [eu, et, eb, ev]
  exact f81_collision h.2.1 f g j

end GTRQuarnets
