module

public import ExactCycleTest.Geometry
public import ExactCycleTest.Grid
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Constructions
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators
namespace ExactCycleTest

theorem four_dense_bound (F : CF → ℝ) (hF : Continuous F) (α : ℝ)
    (h : ∀ p, fourImage p → F p ≤ α)
    (p : CF) (hp : simplex p) : F p ≤ α := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image p Finset.univ_nonempty
  let e := Equiv.swap (2 : Axis) i
  have he : e 2 = i := Equiv.swap_apply_left _ _
  let q := branch i (1/6)
  have hq := branch_simplex i (x := 1/6) (by norm_num) (by norm_num)
  let mix (t : ℝ) : CF := fun j => (1-t)*p j + t*q j
  have hm : Continuous mix := by
    exact continuous_pi fun j =>
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
  have him : ∀ t ∈ Set.Ioc (0 : ℝ) 1, fourImage (mix t) := by
    rintro t ⟨ht,ht'⟩
    have hs : simplex (mix t ∘ e) := by
      constructor
      · intro j
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hp.1 _))
          (mul_nonneg ht.le (hq.1 _))
      · rw [show (∑ j, (mix t ∘ e) j) = ∑ j, mix t j from Equiv.sum_comp e _]
        unfold mix
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2]
        have := hq.2
        unfold q
        rw [this]; ring
    have hj (j : Axis) (hj : 2 ≠ j) : (mix t ∘ e) 2 < (mix t ∘ e) j := by
      have hn : i ≠ e j := he ▸ (e.injective.ne hj)
      have h₁ := mul_le_mul_of_nonneg_left (hi (e j) (Finset.mem_univ _))
        (sub_nonneg.mpr ht')
      simp only [Function.comp_apply, mix, q, branch, he, hn, ↓reduceIte]
      linarith
    have hx : 0 < (mix t ∘ e) 2 := by
      have hz := mul_nonneg (sub_nonneg.mpr ht') (hp.1 i)
      simp only [Function.comp_apply, mix, q, branch, he, ↓reduceIte]
      linarith
    exact ⟨e, _, _, _, four_cycle_inverse _ hs hx (hj 0 (by decide)) (hj 1 (by decide))⟩
  have hc : closure (Set.Ioc (0:ℝ) 1) ⊆ {t | F (mix t) ≤ α} :=
    closure_minimal (fun t ht => h _ (him t ht)) (isClosed_le (hF.comp hm) continuous_const)
  rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 1)] at hc
  have h0 : F (mix 0) ≤ α := hc ⟨le_rfl, zero_le_one⟩
  simpa [mix] using h0

theorem four_size_obstruction (n : ℕ) (w : Counts → ℝ) (α : ℝ)
    (h : ∀ p, fourImage p → randomized n p w ≤ α)
    (p : CF) (hp : simplex p) : randomized n p w ≤ α := by
  refine four_dense_bound (fun q => randomized n q w) ?_ α h p hp
  unfold randomized mass likelihood
  apply continuous_finsetSum
  intro c _
  apply continuous_const.mul
  apply continuous_const.mul
  apply continuous_finsetProd
  intro i _
  exact (continuous_apply _).pow _

end ExactCycleTest
