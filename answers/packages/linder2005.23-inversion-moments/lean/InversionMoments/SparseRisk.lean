module

public import InversionMoments.SparseCount
public import InversionMoments.SecondEdge

open scoped Classical

public section

namespace InversionMoments

open Finset

private theorem fact_second (mu : ℝ) (hm : 0 ≤ mu) :
    HasSum (fun m : ℕ => poissonMass mu m * (m:ℝ) * ((m:ℝ)-1)) (mu^2) := by
  let F (m : ℕ) := poissonMass mu m * (m:ℝ) * ((m:ℝ)-1)
  have g : HasSum (fun m => F (m+1)) (mu^2) := by
    rw [sq]
    refine ((mean_count mu hm).mul_left mu).congr_fun fun m => ?_
    unfold F poissonMass
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    rw [add_sub_cancel_right]
    have y : 0 < (m : ℝ) + 1 := by positivity
    field_simp
  simpa only [F,sum_range_one,Nat.cast_zero,mul_zero,zero_mul,add_zero] using
    (hasSum_nat_add_iff (f := F) 1).mp g

private theorem mean_deviation (mu : ℝ) (hm : 0 < mu) :
    Summable (fun m : ℕ => poissonMass mu m * |(m:ℝ)-mu|) ∧
    ∑' m : ℕ, poissonMass mu m * |(m:ℝ)-mu| ≤ Real.sqrt mu := by
  have p := poisson_normalized mu hm.le
  have g := (((fact_second mu hm.le).add ((mean_count mu hm.le).mul_right (1-2*mu))).add
    (p.2.mul_right (mu^2+mu))).mul_right (1 / (2*Real.sqrt mu))
  have u : 0 < Real.sqrt mu := Real.sqrt_pos.mpr hm
  have b (m : ℕ) :
      poissonMass mu m * |(m:ℝ)-mu| ≤
      (poissonMass mu m * (m:ℝ) * ((m:ℝ)-1) +
        poissonMass mu m * (m:ℝ) * (1-2*mu) + poissonMass mu m * (mu^2+mu)) *
          (1 / (2*Real.sqrt mu)) := by
    have a : |(m:ℝ)-mu| ≤ (((m:ℝ)-mu)^2+mu) / (2*Real.sqrt mu) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (|(m:ℝ)-mu| - Real.sqrt mu),sq_abs ((m:ℝ)-mu),
        Real.sq_sqrt hm.le]
    exact (mul_le_mul_of_nonneg_left a (p.1 m)).trans_eq (by ring)
  have t := Summable.of_nonneg_of_le (fun m => mul_nonneg (p.1 m) (abs_nonneg _)) b g.summable
  refine ⟨t,(t.tsum_le_tsum b g.summable).trans (g.tsum_eq.trans_le ?_)⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt hm.le]

theorem sparse_risk (n L : ℕ) (hn : 2 ≤ n) (hp : 0 < L) (hl : L ≤ n)
    (pi : Fin L → ℝ) (p : ∀ i, 0 < pi i) (hpi : exposure pi = 1)
    (C : ℝ) (hc : 0 ≤ C) (c : ∀ i, -Real.log (pi i) ≤ C)
    (mu : ℝ) (hm : 0 < mu)
    (w d : (m : ℕ) → (Fin m → Fin n) → (Fin m → Fin L) → ℝ)
    (wn : ∀ m x y, 0 ≤ w m x y) (ws : ∀ m x, ∑ y, w m x y = 1)
    (hd : ∀ m x y, ∃ X, isOrder X ∧ orbitBest pi X (applyHistory X (marks x y)) (d m x y)) :
    let terms := fun m => poissonMass mu m * errorByCount n L m mu (w m) (d m)
    Summable terms ∧
      ∑' m, terms m ≤ Real.sqrt mu + mu*C/Real.log n + (2*mu^2 + mu) * (2 * L / n) := by
  intro terms
  have g := mean_deviation mu hm
  have p0 := (poisson_normalized mu hm.le).1
  have e := mean_count mu hm.le
  have h := (g.1.hasSum.add (e.mul_right (C / Real.log n))).add
    (((fact_second mu hm.le).mul_right 2 |>.add e).mul_right ((2:ℝ) * L / n))
  have j (m : ℕ) := expected_gap n L m hn hp hl pi p hpi C hc c mu (w m) (d m) (wn m) (ws m) (hd m)
  have k (m : ℕ) :
      terms m ≤ poissonMass mu m * |(m:ℝ)-mu| +
        poissonMass mu m * m * (C/Real.log n) +
        (poissonMass mu m * m * ((m:ℝ)-1) * 2 + poissonMass mu m * m) * (2 * L / n) := by
    exact (mul_le_mul_of_nonneg_left (j m).2 (p0 m)).trans_eq (by ring)
  have a := Summable.of_nonneg_of_le (fun m => mul_nonneg (p0 m) (j m).1) k h.summable
  refine ⟨a,(a.tsum_le_tsum k h.summable).trans (h.tsum_eq.trans_le ?_)⟩
  rw [← mul_div_assoc,mul_comm (mu^2)]
  exact add_le_add (add_le_add g.2 le_rfl) le_rfl

end InversionMoments
