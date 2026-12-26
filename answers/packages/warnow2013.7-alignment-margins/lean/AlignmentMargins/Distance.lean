module
public import AlignmentMargins.ProductTest

@[expose] public section

open AlignmentMargins Finset Filter
namespace AlignmentMarginsProof

/-- `thm:failure` The pairwise score is the affine transform of mismatch frequency. -/
lemma score_correction {X : Type*} {q L : ℕ} (hq : 2 ≤ q)
    (symbols : X → Fin L → Fin q) (A : Table X L) (i j : X)
    (h : (matching A i j).Nonempty) :
    pairedScore symbols A i j = 1 - (q:ℝ)/(q-1:ℝ) *
      mismatchMean (matching A i j) (fun p => decide (symbols i p.1 ≠ symbols j p.2)) := by
  let W := matching A i j
  have hc : (0:ℝ) < W.card := by exact_mod_cast card_pos.mpr h
  have hq' : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have h₁ (x y : Fin q) :
      (if x = y then (1:ℝ) else -1/(q-1:ℝ)) =
        1 - ((q:ℝ)/(q-1:ℝ)) * (if decide (x ≠ y) = true then 1 else 0) := by
    by_cases hx : x = y
    · simp [hx]
    simp [hx]
    field_simp
    ring
  unfold pairedScore mismatchMean
  dsimp only
  simp_rw [h₁]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum,sum_boole]
  rw [sub_div,div_self hc.ne',mul_div_assoc]

/-- `thm:failure` Convergence of the corrected distances. -/
lemma corrected_convergence {n : ℕ} (M : Model n) (i j : Fin n) (g : ℕ → ℝ)
    (hg : Tendsto g atTop (nhds (corr M i j))) :
    (∀ᶠ m in atTop, 0 < g m) ∧
      Tendsto (fun m => -Real.log (g m)) atTop (nhds (modelDistance M i j)) := by
  have hp := (corr_box M i j).1
  exact ⟨hg.eventually_const_lt hp,(hg.log hp.ne').neg⟩

/-- `thm:predict` A simultaneous correlation interval for arbitrary estimated matchings. -/
lemma matching_interval {n q m : ℕ} (hq : 2 ≤ q) (M : Model n) (i j : Fin n)
    (H : Finset (Fin m × Fin m)) (hH : H.Nonempty)
    (d : Fin m × Fin m → Bool) (t : ℝ)
    (hr : |mismatchMean H d - ((q-1:ℝ)/q)*(1-corr M i j)| ≤ t) :
    ∀ A : Finset (Fin m × Fin m), A.Nonempty →
      let a := mismatchMean A d
      let r := projectionError A H + t
      max 0 (1-(q:ℝ)/(q-1:ℝ)*(a+r)) ≤ corr M i j ∧
        corr M i j ≤ min 1 (1-(q:ℝ)/(q-1:ℝ)*(a-r)) := by
  intro A hA
  apply corr_interval hq M
  exact (abs_sub_le _ (mismatchMean H d) _).trans
    (add_le_add (mismatch_projection_bound m A H hA hH d) hr)

end AlignmentMarginsProof
