module
public import BrownianSearch.Profile
import Mathlib.Tactic
@[expose] public noncomputable section
namespace BrownianSearch
open scoped Classical

open Set

theorem shapeIdentity (u r k : ℝ) (hu : 0 < u) (top : u ≤ 1) :
    u*(2-u) * (r/(2*u) + 2*(k+1/4)*r/(4-u))^3 =
    (2*r)^3 * shape k (1/u-1) := by
  have h : 0 < 4-u := by linarith
  have ht : 0 < 3 + 4*(1/u-1) := by
    have : 1 ≤ 1/u := (le_div_iff₀ hu).mpr (by simpa)
    linarith
  unfold shape
  field_simp
  ring

theorem increasing : StrictMonoOn level (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · unfold level
    apply continuousOn_const.add
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    change 0 ≤ x at hx
    positivity
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  have dx := hasDerivAt_id' x
  have den : 0 < 8*x^2+12*x+3 := by positivity
  have f : HasDerivAt level (4*x*(2*x+3)*(4*x+3)^2/(8*x^2+12*x+3)^2) x := by
    have g := (((((dx.pow 2).const_mul 2).mul ((dx.const_mul 8).add_const 9)).div
      ((((dx.pow 2).const_mul 8).add (dx.const_mul 12)).add_const 3) den.ne').const_add 2)
    convert! g using 1
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Nat.cast_ofNat, Nat.reduceSub]
    field_simp
    ring
  rw [f.deriv]
  positivity

theorem shapeD (k x : ℝ) (hx : 0 ≤ x) :
    deriv (shape k) x = ((k+x+1)^2 * (8*x^2+12*x+3)/(4*x+3)^4) * (level x - k) := by
  have dx := hasDerivAt_id' x
  have den : 0 < 3+4*x := by positivity
  have dl : 0 < 8*x^2+12*x+3 := by positivity
  have g := (((((dx.const_mul 2).const_add 1).mul
    (((dx.const_add 1).add_const k).pow 3)).mul (dx.const_add 1)).div
    (((dx.const_mul 4).const_add 3).pow 3) (by change (3+4*x)^3 ≠ 0; positivity))
  have e : 0 < 4*x+3 := by positivity
  unfold shape level
  refine g.deriv.trans ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub]
  field_simp
  ring

theorem minimumAt (k a : ℝ) (hk : -1/4 ≤ k) (ha : 0 ≤ a)
    (choice : (a = 0 ∧ k ≤ 2) ∨ (0 < a ∧ level a = k)) :
    ShapeMin k a ∧ ∀ y : ℝ, 0 ≤ y → y ≠ a → shape k a < shape k y := by
  have cont : ContinuousOn (shape k) (Ici 0) := by
    unfold shape
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    change 0 ≤ x at hx
    positivity
  have hp (x : ℝ) (hx : 0 ≤ x) : 0 < (k+x+1)^2 * (8*x^2+12*x+3)/(4*x+3)^4 := by
    have : 0 < k+x+1 := by linarith
    positivity
  have strict (y : ℝ) (hy : 0 ≤ y) (ne : y ≠ a) : shape k a < shape k y := by
    rcases lt_or_gt_of_ne ne with l | r
    · have down : StrictAntiOn (shape k) (Icc 0 a) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (cont.mono Icc_subset_Ici_self)
        intro x hx
        rw [interior_Icc] at hx
        have lt := increasing (show x ∈ Ici 0 from hx.1.le) (show a ∈ Ici 0 from ha) hx.2
        have eq := choice.resolve_left (fun t => (hy.trans_lt l).ne' t.1)
        rw [shapeD _ _ hx.1.le]
        exact mul_neg_of_pos_of_neg (hp x hx.1.le) (sub_neg.mpr (lt.trans_eq eq.2))
      exact down ⟨hy,l.le⟩ ⟨ha,le_rfl⟩ l
    · have up : StrictMonoOn (shape k) (Ici a) := by
        apply strictMonoOn_of_deriv_pos (convex_Ici _) (cont.mono (Ici_subset_Ici.mpr ha))
        intro x hx
        rw [interior_Ici, mem_Ioi] at hx
        have pos := ha.trans hx.le
        have lt := increasing (show a ∈ Ici 0 from ha) (show x ∈ Ici 0 from pos) hx
        have ak : k ≤ level a := by
          rcases choice with ⟨rfl, c⟩ | ⟨_, c⟩
          · simpa [level] using c
          · exact c.ge
        rw [shapeD _ _ pos]
        exact mul_pos (hp x pos) (sub_pos.mpr (ak.trans_lt lt))
      exact up le_rfl r.le r
  refine ⟨⟨ha, fun y hy => ?_⟩, strict⟩
  by_cases e : y = a
  · exact e ▸ le_rfl
  exact (strict y hy e).le

theorem threshold (k : ℝ) (hk : -1/4 ≤ k) :
    ∃! a, ShapeMin k a ∧ (0 < a ↔ 2 < k) := by
  have ex : ∃ a, 0 ≤ a ∧ ((a = 0 ∧ k ≤ 2) ∨ (0 < a ∧ level a = k)) := by
    rcases le_or_gt k 2 with h | h
    · exact ⟨0, le_rfl, Or.inl ⟨rfl, h⟩⟩
    have kp : 0 < k := by linarith
    have cont : ContinuousOn level (Icc 0 k) := by
      unfold level
      apply continuousOn_const.add
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro x hx
      have : 0 ≤ x := hx.1
      positivity
    have top : k ≤ level k := by
      unfold level
      rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 8*k^2+12*k+3)]
      nlinarith [show 0 < k^3 by positivity]
    obtain ⟨a, ha, eq⟩ := intermediate_value_Icc kp.le cont
      (show k ∈ Icc (level 0) (level k) from ⟨by simpa [level] using h.le, top⟩)
    have pos : 0 < a := lt_of_le_of_ne ha.1 (by
      intro e; subst a; simp [level] at eq; linarith)
    exact ⟨a, pos.le, Or.inr ⟨pos, eq⟩⟩
  obtain ⟨a, ha, choice⟩ := ex
  obtain ⟨ok, strict⟩ := minimumAt k a hk ha choice
  refine ⟨a, ⟨ok, ?_⟩, ?_⟩
  · rcases choice with ⟨rfl, h⟩ | ⟨p, eq⟩
    · simp [not_lt.mpr h]
    have h := increasing (show (0:ℝ) ∈ Ici 0 from le_rfl) (show a ∈ Ici 0 from ha) p
    simpa [p, ← eq, level] using h
  · intro b e
    by_contra ne
    exact (strict b e.1.1 ne).not_ge (e.1.2 a ha)

end BrownianSearch
