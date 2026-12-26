module
public import DependentScores.Compare
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DependentScores
open Finset
open scoped Classical

variable {X : Type} [Fintype X]

variable {K : X → X → ℝ} {p g h : X → ℝ}

open Filter Topology
variable {Y : Type} [Fintype Y]

theorem mixture (p : X → ℝ) (e : X → Y → ℝ) (f : X × Y → ℝ) :
    avg (mixed p e) f = avg p (fun i => avg (e i) (fun a => f (i,a))) := by
  simp only [avg,Fintype.sum_prod_type,mixed,mul_sum,mul_assoc]

private lemma mixed_prob (hp : law p) (e : X → Y → ℝ) (he : ∀ x, law (e x)) :
    law (mixed p e) := by
  refine ⟨fun z => mul_nonneg (hp.1 _) ((he z.1).1 _),?_⟩
  simp [Fintype.sum_prod_type,mixed,← mul_sum,(he _).2,hp.2]

theorem hidden_model (m : Model K p) (e : X → Y → ℝ) (he : ∀ x, law (e x)) :
    Model (hiddenKernel K e) (mixed p e) := by
  refine ⟨fun z => mixed_prob (m.rows z.1) e he, mixed_prob m.prob e he,?_⟩
  intro z
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ x, p x * K x z.1 * e z.1 z.2 := by
      apply sum_congr rfl
      intro x _
      unfold mixed hiddenKernel
      dsimp only
      rw [← sum_mul,← mul_sum,(he x).2]
      ring
    _ = mixed p e z := by rw [← sum_mul,m.stat]; rfl

theorem lift_poisson (m : Model K p) (irr : joined K) (e : X → Y → ℝ) (he : ∀ x, law (e x))
    (f : X × Y → ℝ) :
    ∃ u, poisson (hiddenKernel K e) (mixed p e) f u := by
  let b := fun x => avg (e x) (fun a => f (x,a))
  obtain ⟨v,hv⟩ := corrector K p b m.rows m.prob m.stat irr
  let u := fun z : X × Y => f z - b z.1 + v z.1
  have eq (x) : avg (e x) (fun a => u (x,a)) = v x := by
    simp only [u,avg,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,(he x).2,one_mul]
    change b x - b x + v x = v x
    ring
  refine ⟨u,?_⟩
  intro z
  change f z - avg (mixed p e) f = u z - avg (mixed (K z.1) e) u
  rw [mixture,mixture]
  simp only [eq]
  change f z - avg p b = f z - b z.1 + v z.1 - avg (K z.1) v
  linarith only [hv z.1]

variable {I : Type} [Fintype I]

theorem hidden_consistency (m : Model K p) (irr : joined K) (e : X → Y → ℝ)
    (he : ∀ x, law (e x)) (G : X × Y → I → ℝ) :
    let r := risk (hiddenKernel K e) (mixed p e) G
    (Tendsto r atTop (𝓝 0) ↔ ∀ i, 0 < avg p (fun x => avg (e x) (fun a => G (x,a) i))) ∧
    (Tendsto r atTop (𝓝 0) → Summable r) := by
  have hm := hidden_model m e he
  have sol := lift_poisson m irr e he
  have lem := score_criterion hm sol G
  refine ⟨?_,fun lim => summable_risk hm sol G (lem.mp lim)⟩
  simpa only [mixture] using lem

end DependentScores
