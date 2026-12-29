module

public import AggregateSplits.Circle
public import AggregateSplits.PairPower

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

theorem quad_unique {a b c d w x y z : ℕ}
    (h : a < b ∧ b < c ∧ c < d) (g : w < x ∧ x < y ∧ y < z)
    (he : ({a,b,c,d} : Finset ℕ) = {w,x,y,z}) :
    a = w ∧ b = x ∧ c = y ∧ d = z := by
  have hm (i : ℕ) : i = a ∨ i = b ∨ i = c ∨ i = d ↔
      i = w ∨ i = x ∨ i = y ∨ i = z := by
    simpa using (Finset.ext_iff.mp he i)
  have h1 := (hm a).mp (by simp)
  have h2 := (hm b).mp (by simp)
  have h3 := (hm c).mp (by simp)
  have h4 := (hm d).mp (by simp)
  omega

omit [DecidableEq E] in
theorem crossing_count {E : Type*} [Fintype E] (n : ℕ) (D : E ↪ ℕ × ℕ) (hD : labels n D) :
    (crossings D).card ≤ n.choose 4 := by
  let f := fun a : E × E => ({(D a.1).1, (D a.2).1, (D a.1).2, (D a.2).2} : Finset ℕ)
  have hs : Set.MapsTo f (crossings D) (powersetCard 4 (range n)) := by
    intro a ha
    have h := (mem_filter.mp ha).2
    unfold interlaces at h
    have ht := ((hD _).mp ⟨a.2,rfl⟩).2.1
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · intro i hi
      simp [f] at hi
      exact mem_range.mpr (by omega)
    · rcases h with ⟨h1,h2,h3⟩
      simp [f, h1.ne, h2.ne, h3.ne, (h1.trans h2).ne, (h2.trans h3).ne,
        (h1.trans (h2.trans h3)).ne]
  have hi : Set.InjOn f (crossings D) := by
    intro a ha b hb he
    obtain ⟨h1,h2,h3,h4⟩ := quad_unique (mem_filter.mp ha).2 (mem_filter.mp hb).2 he
    exact Prod.ext (D.injective (Prod.ext h1 h3)) (D.injective (Prod.ext h2 h4))
  simpa [card_powersetCard] using card_le_card_of_injOn f hs hi

omit [DecidableEq E] in
theorem crossing_bound {E : Type*} [Fintype E] (n : ℕ) (D : E ↪ ℕ × ℕ) (hD : labels n D)
    (u τ : ℝ) :
    prob (gaussianScores E) {z | pairEvent (crosses D) u (fun e => z e + τ)} ≤
      (n.choose 4 : ℝ) * (1 - normalCDF (u-τ))^2 := by
  let A := fun a : E × E => {z : E → ℝ | u-τ < z a.1 ∧ u-τ < z a.2}
  have h (a : E × E) (ha : a ∈ crossings D) :
      (gaussianScores E).real (A a) = (1 - normalCDF (u-τ))^2 := by
    have hne : a.1 ≠ a.2 := by
      intro he
      have hi := (mem_filter.mp ha).2.1
      rw [he] at hi
      exact lt_irrefl _ hi
    have he := ((iid E).indepFun hne).measure_inter_preimage_eq_mul
      (Set.Ioi (u-τ)) (Set.Ioi (u-τ)) measurableSet_Ioi measurableSet_Ioi
    rw [(coord a.1).measure_preimage measurableSet_Ioi.nullMeasurableSet,
      (coord a.2).measure_preimage measurableSet_Ioi.nullMeasurableSet] at he
    rw [← normal_tail, sq, prob, ← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal he
  have hs : {z : E → ℝ | pairEvent (crosses D) u (fun e => z e + τ)} ⊆
      ⋃ a ∈ crossings D, A a := by
    rintro z ⟨i,j,_,(he|he),hi,hj⟩
    · exact Set.mem_iUnion₂.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,he⟩,
        sub_lt_iff_lt_add.mpr hi, sub_lt_iff_lt_add.mpr hj⟩
    · exact Set.mem_iUnion₂.mpr ⟨(j,i),mem_filter.mpr ⟨mem_univ _,he⟩,
        sub_lt_iff_lt_add.mpr hj, sub_lt_iff_lt_add.mpr hi⟩
  refine (measureReal_mono hs (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ A).trans ?_)
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast crossing_count n D hD) (sq_nonneg _)

theorem crossing_ratio (n : ℕ) (hn : 4 ≤ n) :
    (n.choose 4 : ℝ) ≤ (1 + 20/(n:ℝ))/6 * (excludedCount n : ℝ)^2 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 4
  norm_num [Nat.descFactorial_succ, Nat.factorial] at h
  have he : 2 * excludedCount n = (n-2) * (n-3) := by
    rw [Nat.sub_mul]
    obtain ⟨hx, hy, _⟩ := count_formula n hn
    omega
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hx : ((n:ℝ)-3)*((n-2)*((n-1)*n)) = 24*(n.choose 4:ℝ) := by
    have h' := congrArg Nat.cast (α := ℕ) (β := ℝ) h
    push_cast [Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
      Nat.cast_sub (show 1 ≤ n by omega)] at h'
    exact h'
  have hy : 2 * (excludedCount n : ℝ) = (n-2 : ℝ) * (n-3) := by
    have h' := congrArg Nat.cast (α := ℕ) (β := ℝ) he
    push_cast [Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega)] at h'
    exact h'
  have hi : (n:ℝ) * (n * (n-1)) ≤ (n+20) * (2*(excludedCount n:ℝ)) := by
    rw [hy]
    linarith only [mul_nonneg (show 0 ≤ (n:ℝ)-4 by linarith) (show 0 ≤ 8*(n:ℝ)-15 by linarith)]
  have hz : (n:ℝ)*(n-1)*(2*(excludedCount n:ℝ)) = 24*(n.choose 4:ℝ) := by
    rw [hy]
    linarith only [hx]
  field_simp
  linarith only [congrArg (fun x : ℝ => (n:ℝ)*x) hz, mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) (excludedCount n))]

theorem crossing_finite {E : Type*} [Fintype E] (n : ℕ) (hn : 4 ≤ n)
    (D : E ↪ ℕ × ℕ) (hD : labels n D) (u τ α : ℝ) (hτ : 0 ≤ τ) (hα : 0 < α ∧ α < 1/2)
    (hc : normalCDF u ^ excludedCount n = 1-α) :
    prob (gaussianScores E) {z | pairEvent (crosses D) u (fun e => z e + τ)} ≤
      (1+20/(n:ℝ))/6 *
        (Real.exp (Real.sqrt 6*(τ*Real.sqrt (Real.log n))) * (-Real.log (1-α)+1/n))^2 := by
  have ht := (calibrated_bounds _ _ hα _ (count_ratio n hn).1 hc).1
  refine (crossing_bound n D hD u τ).trans
    ((mul_le_mul_of_nonneg_right (crossing_ratio n hn) (sq_nonneg _)).trans ?_)
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (cdf_range _).2))
    ((truncated_tail _ _ hτ n hn).trans ?_) _) (by positivity)
  exact mul_le_mul_of_nonneg_left (add_le_add_left ht _) (Real.exp_pos _).le

theorem crossing_power
    (D : ∀ n, Fin (diagonalCount n) ↪ ℕ × ℕ) (hD : ∀ n, 4 ≤ n → labels n (D n))
    (τ u : ℕ → ℝ) (α : ℝ) (hα : 0 < α ∧ α < 1/2) (hτ : ∀ n, 0 ≤ τ n)
    (small : Tendsto (fun n => τ n * Real.sqrt (Real.log (n:ℝ))) atTop (𝓝 0))
    (calibrated : ∀ n, 4 ≤ n → normalCDF (u n) ^ excludedCount n = 1-α) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      prob (gaussianScores (Fin (diagonalCount n)))
        {z | pairEvent (crosses (D n)) (u n) (fun e => z e + τ n)} ≤
        (-Real.log (1-α))^2/6 + ε := by
  intro ε hε
  have he := Real.continuous_exp.continuousAt.tendsto.comp (small.const_mul (Real.sqrt 6))
  have h := (((tendsto_const_div_atTop_nhds_zero_nat (20:ℝ)).const_add 1).div_const 6).mul
    ((he.mul ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_add (-Real.log (1-α)))).pow 2)
  simp only [mul_zero, Real.exp_zero, one_mul, add_zero, one_div, inv_mul_eq_div] at h
  filter_upwards [eventually_ge_atTop 4, h.eventually_lt_const (lt_add_of_pos_right _ hε)]
    with n hn hx
  rw [← one_div] at hx
  exact (crossing_finite n hn (D n) (hD n hn) _ _ _ (hτ n) hα (calibrated n hn)).trans hx.le

end AggregateSplits
