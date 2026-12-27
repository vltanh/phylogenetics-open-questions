module
public import ClockRegions.OptimalPair
public import ClockRegions.Direction
public import ClockRegions.Noise
public import ClockRegions.Lower
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions
open Finset Filter Topology
open scoped Classical

variable {X : Type} [Fintype X]

theorem support_one (A : Family X) (p q : X → ℝ) (hp : p ∈ A.laws)
    (d : ℝ) (hd : 0 < d)
    (best : ∀ v ∈ A.laws, affinity (addNoise d v) q ≤ affinity (addNoise d p) q) :
    supported A (weight (addNoise d p) q) (affinity (addNoise d p) q) := by
  intro v hv
  have pos := positive_shift A d hd p hp
  have diff : expect v (weight (addNoise d p) q) ≤
      expect (addNoise d v) (weight (addNoise d p) q) := by
    apply sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg d))
      (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  apply diff.trans
  apply direction _ _ _ pos
  intro t ht ht'
  have eq : (fun x => (1-t)*addNoise d p x + t*addNoise d v x) =
      addNoise d ((1-t) • p + t • v) := by
    funext x
    simp only [addNoise, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [eq]
  exact best _ (A.convex hp hv (sub_nonneg.mpr ht'.le) ht.le (by ring))

theorem certificates (A B : Family X) (r ε : ℝ) (bound : AffBound A B r)
    (pos : 0 < ε) :
    ∃ g h : X → ℝ, supported A g (r+ε) ∧ supported B h (r+ε) ∧
      ∀ x, 0 < g x ∧ g x * h x = 1 := by
  obtain ⟨d,hd,small⟩ := small_noise (X := X) ε pos
  obtain ⟨p,hp,q,hq,opt⟩ := maximize A B d
  have le := (perturbation p q (A.valid p hp) (B.valid q hq) d hd.le).trans
    (add_le_add (bound p hp q hq) small)
  have a := support_one A p (addNoise d q) hp d hd fun u h => opt u h q hq
  have b := support_one B q (addNoise d p) hq d hd (by
    intro v hv
    rw [reverse_affinity, reverse_affinity (addNoise d q)]
    exact opt p hp v hv)
  refine ⟨_,_,fun u h => (a u h).trans le,
    fun v h => (b v h).trans ?_,weight_bound _ _
      (positive_shift A d hd p hp) (positive_shift B d hd q hq)⟩
  exact (reverse_affinity _ _).le.trans le

theorem sufficient (A B : Family X) (r ε : ℝ) (bound : AffBound A B r)
    (pos : 0 < ε) : ∃ E, errors A B (r+ε) E := by
  obtain ⟨g,h,ha,hb,prod⟩ := certificates A B r ε bound pos
  exact ⟨_,compare_weights A B _ g h ha hb prod⟩


theorem separate (A B : Family X) (r : ℝ) (bound : AffBound A B r) :
    ∃ E, errors A B r E := by
  by_contra! bad
  have fail : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ E : X → Prop, ¬ errors A B (r+ε) E := by
    apply eventually_all.mpr
    intro E
    have no := bad E
    unfold errors at no
    rw [not_and_or] at no
    push Not at no
    rcases no with ⟨p,hp,big⟩ | ⟨q,hq,big⟩
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr big)] with ε he
      exact fun ok => (not_lt.mpr (ok.1 p hp)) (by linarith [he.2])
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr big)] with ε he
      exact fun ok => (not_lt.mpr (ok.2 q hq)) (by linarith [he.2])
  obtain ⟨ε,fail',pos⟩ := (fail.and self_mem_nhdsWithin).exists
  obtain ⟨E,test⟩ := sufficient A B r ε bound pos
  exact fail' E test

end ClockRegions
