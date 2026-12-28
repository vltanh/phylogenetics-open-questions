module
public import StarVariance.Witness
public import StarVariance.ObservableDefs

@[expose] public section
namespace StarVariance

theorem measured_table {Ω I : Type*} [Fintype Ω] [Fintype I] {n m : ℕ} {r : ℚ} {c : ℝ}
    (e : Experiment Ω I n m r c) : measured e = tableVar n m r c := by
  classical
  let f := pearson m c
  let p := outlierMean m f
  let b := outlierJoint m (correlationJoint r) f
  let d := outlierJoint m joint3 f
  have row (i : I) : (∑ j, if j=i then 0 else expect e.w (fun ω => e.Y i ω*e.Y j ω)) =
      ((Fintype.card I : ℚ)-1)*p^2 + 3*((n:ℚ)-4)*((n:ℚ)-5)*(b-p^2) +
        4*((n:ℚ)-4)*(d-p^2) := by
    calc
      _ = ∑ j, (p^2 - (if j=i then p^2 else 0) +
          (if e.overlap i j = 2 then (1:ℚ) else 0)*(b-p^2) +
          (if e.overlap i j = 3 then (1:ℚ) else 0)*(d-p^2)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases he : j = i
        · subst j
          simp [e.diagonal]
        rw [ite_eq_right he,e.pairs i j he,ite_eq_right he]
        by_cases h2 : e.overlap i j = 2
        · simp [pairLaw,h2,b,f]
        by_cases h3 : e.overlap i j = 3
        · simp [pairLaw,h3,d,f]
        simp [pairLaw,h2,h3,independent_outliers,p,f]
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,e.two,e.three]
        simp
        ring
  have nz : (Fintype.card I : ℚ) ≠ 0 := by exact_mod_cast e.nonempty.ne'
  unfold measured
  dsimp only
  rw [indicator_sum_mean e.w e.Y p e.single,
    finite_indicator_variance e.w e.Y p _ _ b d e.nonneg e.mass e.bit e.single row]
  unfold tableVar starVariance
  change _ = varianceNumerator _ _ p b d / _
  field_simp

theorem observed_gap {Ω Λ I : Type*} [Fintype Ω] [Fintype Λ] [Fintype I]
    {n m : ℕ} (hn : 6 ≤ n) (hm : 24 ≤ m)
    (a : Experiment Ω I n m (6/25) calibratedCut)
    (b : Experiment Λ I n m (demeCorrelation (1/3)) calibratedCut) :
    0 < minimumGap n (demeCorrelation (1/3)) (6/25) ∧
    minimumGap n (demeCorrelation (1/3)) (6/25) ≤ measured a - measured b := by
  rw [measured_table,measured_table]
  exact separation n m hn hm

end StarVariance
