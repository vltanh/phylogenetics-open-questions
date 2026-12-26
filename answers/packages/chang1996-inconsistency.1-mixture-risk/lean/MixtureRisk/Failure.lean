module
public import MixtureRisk.Radius
public import MixtureRisk.Generate
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

variable {I : Type} [Fintype I]

theorem failure (X : Type) [Fintype X] [Nonempty X] (size : 1 < q X)
    (w R : I → ℝ) (hw : law w) (hr : ∀ i, 0 ≤ R i) (M : ℝ) (hM : ∀ i, R i ≤ M)
    (i j : I) (wi : 0 < w i) (wj : 0 < w j) (lt : R i < R j)
    (b d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    ∃ δ s r : ℝ, δ ∈ Set.Ioo (0:ℝ) 1 ∧ s ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < r ∧
      ∀ a c e : ℝ, 0 < a → 0 < c → 0 < e → a+c+e < r →
      let P := generated (X := X) w (attenuation R a) (attenuation R b)
        (attenuation R c) (attenuation R d) (attenuation R e)
      ∀ f : ℕ → X × X × X × X → ℝ, (∀ n, law (f n)) →
      (∀ y, Filter.Tendsto (fun n => f n y) Filter.atTop (nhds (P y))) →
      ∀ᶠ n in Filter.atTop, ∀ Q, (∀ y, Q y ∈ Set.Ioc (0:ℝ) 1) → otherFit Q →
        score (f n) Q < score (f n) (smooth (laplace w R b) (laplace w R d) δ s) := by
  have pj := (hr i).trans_lt lt
  have pos := pj.trans_le (hM j)
  have hm := rate_interval w R hw hr j wj pj b hb
  have hn := rate_interval w R hw hr j wj pj d hd
  have tb := bounds R hr b hb.le
  have td := bounds R hr d hd.le
  obtain ⟨δ,s,ε,hδ,hs,he,win⟩ := neighborhood X size w _ _ hw tb td hm hn
    (rate_cov w R hw i j wi wj lt b d hb hd)
  let r := -Real.log (1-ε) / M
  have lr := Real.log_neg (sub_pos.mpr he.2) (sub_lt_self _ he.1)
  refine ⟨δ,s,r,hδ,hs,div_pos (neg_pos.mpr lr) pos,?_⟩
  intro a c e ha hc hedge small P f hf conv
  let p := liftLaw (star (X := X) w (attenuation R b) (attenuation R d)) diag
  have nn := (mixed_law X w _ _ _ _ _ hw (bounds R hr a ha.le) tb
    (bounds R hr c hc.le) td (bounds R hr e hedge.le)).1
  have lead : 1-ε < Real.exp (-M*(a+c+e)) := by
    rw [← Real.log_lt_log_iff (sub_pos.mpr he.2) (Real.exp_pos _),Real.log_exp]
    linarith only [(lt_div_iff₀ pos).mp small]
  have inj : Function.Injective (diag (X := X)) := by
    rintro ⟨a,b,c⟩ ⟨x,y,z⟩ h
    simp only [diag,Prod.mk.injEq] at h ⊢
    exact ⟨h.1,h.2.1,h.2.2.2⟩
  have le : ∀ y, Real.exp (-M*(a+c+e))*p y ≤ P y :=
    lift_lower _ _ inj _ _ nn
      (diagonal_lower w _ _ _ _ _ hw (bounds R hr a ha.le) tb (bounds R hr c hc.le)
        td (bounds R hr e hedge.le) _ (short_edges R M a c e hM (by linarith)))
  have margin (y) (hy : 0 < p y) : (1-ε)*p y < P y :=
    (mul_lt_mul_of_pos_right lead hy).trans_le (le y)
  filter_upwards [eventual_mass p P f ε he.2.le (fun n => (hf n).1) margin conv] with n h
  exact win (f n) (hf n) h

end MixtureRisk
