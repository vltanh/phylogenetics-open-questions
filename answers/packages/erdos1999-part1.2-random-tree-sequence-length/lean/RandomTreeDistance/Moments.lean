module
public import RandomTreeDistance.Law
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomTreeDistance
open Finset Filter
open scoped Classical

namespace WeightedTree
variable {V : Type} [Fintype V] [DecidableEq V] (T : WeightedTree V)

theorem site_law : law T.siteMass := by
  constructor
  · intro ω
    apply prod_nonneg
    intro S _
    have bound := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (T.positive S.val S.property).le)
    cases h : ω S <;> simp [siteSign] <;> linarith [Real.exp_pos (-T.length S.val)]
  · have expand := Fintype.prod_sum (κ := fun _ : T.Edge => Bool)
      (fun S x => (1 + Real.exp (-T.length S.val) * siteSign x) / 2)
    unfold siteMass
    rw [← expand]
    apply prod_eq_one
    intro S _
    simp [siteSign]
    ring

theorem pair_unit (ω : T.EdgeSigns) (i j : V) : |T.pairSign ω i j| = 1 := by
  rw [pairSign,abs_prod]
  apply prod_eq_one
  intro S _
  split
  · exact abs_one
  · cases h : ω S <;> simp [siteSign]

theorem pair_mean (i j : V) :
    avg T.siteMass (fun ω => T.pairSign ω i j) = Real.exp (-T.distance i j) := by
  have expand := Fintype.prod_sum (κ := fun _ : T.Edge => Bool) (fun S x =>
    ((1 + Real.exp (-T.length S.val) * siteSign x) / 2) *
      (if (i ∈ S.val ↔ j ∈ S.val) then 1 else siteSign x))
  simp only [prod_mul_distrib] at expand
  unfold avg siteMass pairSign distance
  rw [← expand, sum_subtype (p := fun S => S ∈ T.splits) T.splits (fun _ => Iff.rfl),
    ← sum_neg_distrib, Real.exp_sum]
  apply prod_congr rfl
  intro S _
  by_cases e : i ∈ S.val ↔ j ∈ S.val <;> simp [e,siteSign] <;> ring

theorem pair_mult (ω : T.EdgeSigns) (i j b : V) :
    T.pairSign ω i b * T.pairSign ω j b = T.pairSign ω i j := by
  unfold pairSign
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro S _
  by_cases hi : i ∈ S.val <;> by_cases hj : j ∈ S.val <;> by_cases hb : b ∈ S.val <;>
    cases h : ω S <;> simp [hi,hj,hb,siteSign]

theorem dist_nonneg (i j : V) : 0 ≤ T.distance i j := by
  exact sum_nonneg fun S hs => ite_nonneg le_rfl (T.positive S hs).le

theorem dist_self (i : V) : T.distance i i = 0 := by
  simp [distance]

theorem dist_le (i j : V) : T.distance i j ≤ T.diameter := by
  exact le_csSup (Set.finite_range _).bddAbove ⟨(i,j),rfl⟩

theorem diam_attained [Nonempty V] : ∃ a b, T.distance a b = T.diameter := by
  obtain ⟨⟨a,b⟩,_,high⟩ := exists_max_image univ
    (fun ij : V × V => T.distance ij.1 ij.2) univ_nonempty
  refine ⟨a,b,le_antisymm (T.dist_le a b) (csSup_le (Set.range_nonempty _) ?_)⟩
  rintro _ ⟨ij,rfl⟩
  exact high ij (mem_univ _)

end WeightedTree

end RandomTreeDistance
