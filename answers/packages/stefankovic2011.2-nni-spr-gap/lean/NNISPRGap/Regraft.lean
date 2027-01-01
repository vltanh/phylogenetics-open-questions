module

public import NNISPRGap.Zero
public import NNISPRGap.Suppress
public import NNISPRGap.BasicEstimates
public import NNISPRGap.Boxes

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

private theorem loss {E : Type} [Fintype E] {n : ℕ} (q : Scale n)
    (hm : Fintype.card E ≤ 2*n) (B : Finset E) {b : E → ℝ}
    (hb : legal b) (hB : total b ≤ q.H) :
    Real.exp (-1/(n:ℝ)) ≤ (∏ e ∈ B, (1-b e)) * (1-q.s)^Fintype.card E := by
  obtain ⟨hn,_,ht,htH,hs,_⟩ := scale_bounds q
  have hd := q.dpos
  have hs0 := q.spos
  have hdH := (q.ds.trans q.st).trans htH
  have hH := q.small
  have hHp := ht.trans_le htH
  have h₁ : 1-q.H ≤ ∏ e ∈ B, (1-b e) := by
    refine le_trans (sub_le_sub_left ?_ 1) (diagonals hb B).1
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
      (fun i _ _ => (hb i).1)) hB
  have h₂ : 1-q.H ≤ (1-q.s)^Fintype.card E := by
    have ha : legal (fun _ : E => q.s) := fun _ => ⟨hs0.le, by linarith⟩
    have hi := (diagonals ha Finset.univ).1
    simp only [Finset.sum_const, Finset.prod_const, Finset.card_univ, nsmul_eq_mul] at hi
    apply le_trans _ hi
    have hmn : (Fintype.card E:ℝ) ≤ 4 * n := by
      exact_mod_cast (show Fintype.card E ≤ 4*n by omega)
    exact sub_le_sub_left ((mul_le_mul hmn q.st hs0.le (by positivity)).trans q.th) _
  have hd' : q.H ≤ 3 * q.H^2 / q.δ := by
    apply (le_div_iff₀ hd).mpr
    nlinarith
  have he : -1/(n:ℝ) ≤ -2*(2*q.H) := by
    apply (div_le_iff₀ (by linarith : (0:ℝ) < n)).mpr
    nlinarith [q.error, mul_le_mul_of_nonneg_left hd' (by linarith : (0:ℝ) ≤ n)]
  refine le_trans (Real.exp_le_exp.mpr he) ?_
  refine le_trans (exp_loss (show 2*q.H ∈ Set.Icc (0:ℝ) (1/2) from
    ⟨by positivity, by linarith⟩)) ?_
  exact le_trans (show 1 - 2*q.H ≤ (1-q.H) * (1-q.H) by nlinarith [sq_nonneg q.H])
    (mul_le_mul h₁ h₂ (by linarith) (by linarith))

/-- **Equation 8** (`eq:projection`). Comparison for a constant clade through an assignment projection and JC edge suppression. -/
theorem projection_site {E X : Type} [Fintype E] {n : ℕ} (q : Scale n)
    (hm : Fintype.card E ≤ 2*n) {f g : Report E X} {x : X} {a b : E → ℝ}
    (ha : legal a) (hb : legal b) (hB : total b ≤ q.H) (h : projection f g q.s a b x) :
    Real.exp (-1/(n:ℝ)) * site f a x ≤ site g b x := by
  obtain ⟨B,i,j,hi,hj,hx,hb'⟩ := h
  have hc : legal (suppress i j a) := by
    intro e
    unfold suppress
    by_cases he : e = i
    · subst e
      rw [Function.update_self]
      obtain ⟨hl,hu⟩ := merged_range (ha i) (ha j)
      exact ⟨(ha i).1.trans ((le_max_left _ _).trans hl), hu.trans (min_le_left _ _)⟩
    · rw [Function.update_of_ne he]
      exact ha e
  have hdrop : site f a x ≤ site (g ∘ zeroOn B) (suppress i j a) x := by
    rw [← collapse_site ha hi hj]
    apply Finset.sum_le_sum
    intro z _
    by_cases he : f z = x
    · simp only [he,hx z he,ite_true,le_refl]
    · rw [ite_eq_right he]
      split <;> simp [(assignment_law ha).1]
  have hs := (scale_bounds q).2.2.2.2.1
  have hsp := q.spos
  have hr : 1-q.s ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hcomp : ∀ e ∉ B, ∀ t, (1-q.s) * change (suppress i j a e) t ≤ change (b e) t := by
    intro e he t
    rcases hb' e he with h₁|h₁ <;> rw [h₁]
    · exact mul_le_of_le_one_left ((change_valid (hc e)).1.1 t) hr.2
    · exact (floor_legal hc (show q.s ∈ Set.Icc (0:ℝ) (3/4) from
        ⟨hsp.le,by linarith⟩)).2 e t
  have hp : 0 ≤ site f a x := Finset.sum_nonneg fun z _ =>
    ite_nonneg ((assignment_law ha).1 z) le_rfl
  refine le_trans ?_ (zero_bound hb hc g x B hr hcomp)
  exact mul_le_mul (loss q hm B hb hB) hdrop hp
    ((Real.exp_pos _).le.trans (loss q hm B hb hB))


end NNISPRGap
