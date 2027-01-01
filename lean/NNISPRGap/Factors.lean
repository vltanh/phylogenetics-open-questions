module

public import NNISPRGap.Small

@[expose] public noncomputable section

namespace NNISPRGap

open scoped Classical

theorem diagonals {E : Type} {a : E → ℝ} (ha : legal a) (S : Finset E) :
    1 - (∑ e ∈ S, a e) ≤ (∏ e ∈ S, (1 - a e)) ∧
    (∏ e ∈ S, (1 - a e)) ≤ 1 - (∑ e ∈ S, a e) + (∑ e ∈ S, a e)^2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hp := (ha i).1
    have hd : 0 ≤ 1 - a i := by linarith [(ha i).2]
    have hS : 0 ≤ ∑ e ∈ S, a e := Finset.sum_nonneg fun e _ ↦ (ha e).1
    have hm := mul_nonneg hp hS
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left ih.1 hd)
      linarith only [hm]
    · refine le_trans (mul_le_mul_of_nonneg_left ih.2 hd) ?_
      linarith only [hm, mul_nonneg hp (sq_nonneg (∑ e ∈ S, a e)), sq_nonneg (a i)]

private theorem massAt_split {E : Type} [Fintype E] (a : E → ℝ) (z : E → Letter) :
    massAt a z = (∏ e ∈ flips z, a e / 3) * ∏ e ∈ (flips z)ᶜ, (1 - a e) := by
  rw [massAt, ← Finset.prod_mul_prod_compl (flips z)]
  congr 1
  · refine Finset.prod_congr rfl fun e he ↦ ?_
    exact ite_eq_right (Finset.mem_filter.mp he).2
  · refine Finset.prod_congr rfl fun e he ↦ ?_
    have hz : z e = 0 := by simpa [flips] using he
    exact ite_eq_left hz

/-- **Lemma 2** (`lem:site`). Lower bound from an assignment of edge increments. -/
theorem reconstruction {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} {x : X} {z : E → Letter} (h : f z = x)
    {b : ℝ} (hb : 0 ≤ b) (hz : ∀ e ∈ flips z, b ≤ a e) :
    (b/3) ^ (flips z).card * (1 - total a) ≤ site f a x := by
  refine le_trans ?_ (site_witness ha h)
  rw [massAt_split]
  apply mul_le_mul_of_nonneg
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      (fun e he ↦ div_le_div_of_nonneg_right (hz e he) (by norm_num))
  · refine le_trans ?_ (diagonals ha (flips z)ᶜ).1
    exact sub_le_sub_left (Finset.sum_le_univ_sum_of_nonneg fun e ↦ (ha e).1) _
  · positivity
  · exact Finset.prod_nonneg fun e _ ↦ by linarith [(ha e).2]

/-- **Lemma 2** (`lem:site`). One-change upper estimate for a site. -/
theorem one_change {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} {x : X} {z : E → Letter} {i : E} (hz : flips z = {i})
    (h : ∀ y, f y = x → (flips y).card < 2 → y = z) :
    site f a x ≤ a i/3 + total a ^ 2 := by
  refine (unique_site ha z h).trans (add_le_add_left ?_ _)
  rw [massAt_split, hz, Finset.prod_singleton]
  exact mul_le_of_le_one_right (div_nonneg (ha i).1 (by norm_num))
    (Finset.prod_le_one₀ (fun e _ ↦ by linarith [(ha e).2])
      (fun e _ ↦ sub_le_self _ (ha e).1))

/-- **Lemma 2** (`lem:site`). Bounds for a constant relative pattern. -/
theorem no_change {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} (h : ∀ y, f y = f 0 → (flips y).card < 2 → y = 0) :
    1 - total a ≤ site f a (f 0) ∧ site f a (f 0) ≤ 1 - total a + 2 * total a ^ 2 := by
  have hd : 1 - total a ≤ massAt a 0 ∧ massAt a 0 ≤ 1 - total a + total a ^ 2 := by
    simpa [total, massAt, change] using diagonals ha Finset.univ
  refine ⟨hd.1.trans (site_witness ha rfl), (unique_site ha 0 h).trans ?_⟩
  linarith only [hd.2]

end NNISPRGap
