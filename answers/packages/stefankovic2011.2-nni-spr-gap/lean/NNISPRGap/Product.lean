module

public import NNISPRGap.Model

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem change_valid {a : ℝ} (ha : a ∈ Set.Icc 0 (3/4 : ℝ)) :
    pmf (change a) ∧ ∀ c, change a c ≤ 1-a := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro c
    unfold change
    split <;> linarith [ha.1, ha.2]
  · norm_num [Letter, change, Fintype.sum_prod_type, Fin.sum_univ_two, Prod.ext_iff]
    ring
  · intro c
    unfold change
    split <;> linarith [ha.2]

theorem assignment_law {E : Type} [Fintype E] {a : E → ℝ} (ha : legal a) :
    pmf (massAt a) := by
  constructor
  · exact fun z => Finset.prod_nonneg fun e _ => (change_valid (ha e)).1.1 (z e)
  · unfold massAt
    rw [← Fintype.prod_sum (κ := fun _ : E => Letter) (fun e => change (a e))]
    exact Finset.prod_eq_one fun e _ => (change_valid (ha e)).1.2

theorem site_law {E X : Type} [Fintype E] [Fintype X] {a : E → ℝ} (ha : legal a)
    (f : Report E X) : pmf (site f a) := by
  have hp := assignment_law ha
  constructor
  · exact fun x => Finset.sum_nonneg fun z _ => ite_nonneg (hp.1 z) le_rfl
  · unfold site
    rw [Finset.sum_comm]
    simp [hp.2]

theorem site_witness {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} {x : X} {z : E → Letter} (h : f z = x) :
    massAt a z ≤ site f a x := by
  unfold site
  rw [← Finset.sum_filter]
  exact Finset.single_le_sum (fun u _ => (assignment_law ha).1 u)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩)

/-- **Lemma 2** (`lem:site`). Multiplicative comparison of sites under a change of fit. -/
theorem compare_site {E X : Type} [Fintype E] {a b : E → ℝ} (ha : legal a)
    (f : Report E X) (x : X) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ e c, r * change (a e) c ≤ change (b e) c) :
    r ^ Fintype.card E * site f a x ≤ site f b x := by
  unfold site
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  unfold massAt
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀
    (fun e _ => mul_nonneg hr ((change_valid (ha e)).1.1 (z e))) (fun e _ => h e (z e))

end NNISPRGap
