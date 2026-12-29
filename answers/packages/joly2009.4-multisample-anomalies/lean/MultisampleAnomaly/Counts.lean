import MultisampleAnomaly.Main

/-!
Count reduction certificates and an arbitrary-sampling existence theorem for
the explicitly defined finite count formula. The labeled-genealogy moment
derivation and the continuous-time threshold classification are in the paper
and extension note; no stochastic-process equivalence is claimed formalized.
-/
namespace MultisampleAnomaly

private theorem depth_zero (i : ℕ) (t : Tree) (h : occurrences i t = 0) :
    totalDepth i t = 0 := by
  revert h
  induction t with
  | leaf j => intro h; rfl
  | fork a b iha ihb =>
      intro h
      have ha : occurrences i a = 0 := by simp only [occurrences] at h; omega
      have hb : occurrences i b = 0 := by simp only [occurrences] at h; omega
      simp [totalDepth, ha, hb, iha ha, ihb hb]

private theorem complement_zero (i : ℕ) (t : Tree) (h : occurrences i t = 0) :
    complementPieces i t = 1 := by
  cases t with
  | leaf j =>
      have hj : j ≠ i := by simpa [occurrences] using h
      simp [complementPieces, hj]
  | fork a b =>
      simp only [occurrences] at h
      simp only [complementPieces, h, if_true]

/-- The maximal pure subtrees of the complement of one leaf are its path siblings. -/
theorem complement_is_depth (i : ℕ) (t : Tree) (h : occurrences i t = 1) :
    complementPieces i t = totalDepth i t := by
  revert h
  induction t with
  | leaf j =>
      intro h
      have hj : j = i := by simpa [occurrences] using h
      simp [complementPieces, totalDepth, hj]
  | fork a b iha ihb =>
      intro h
      have hab : occurrences i a + occurrences i b = 1 := h
      have hn : occurrences i a + occurrences i b ≠ 0 := by omega
      simp only [complementPieces, hn, if_false, totalDepth]
      have hc : (occurrences i a = 1 ∧ occurrences i b = 0) ∨
          (occurrences i a = 0 ∧ occurrences i b = 1) := by omega
      rcases hc with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · rw [iha ha, complement_zero i b hb, depth_zero i b hb, ha, hb]
      · rw [complement_zero i a ha, ihb hb, depth_zero i a ha, ha, hb]
        omega

theorem root_cherry_recurrence (k : ℕ) :
    (((k:ℝ)+4)*((k:ℝ)+3)/2) * (2/(3*((k:ℝ)+3))) =
      1 + (((k:ℝ)+2)*((k:ℝ)+1)/2) * (2/(3*((k:ℝ)+2))) := by
  have h₂ : (k:ℝ)+2 ≠ 0 := by positivity
  have h₃ : (k:ℝ)+3 ≠ 0 := by positivity
  field_simp
  <;> ring

/-- The probability that B remains singleton after reaching k lineages telescopes. -/
theorem singleton_survival_step (n k : ℝ) (hn : 1 < n) :
    (k*(k-1)/(n*(n-1))) * ((n-1)/(n+1)) = k*(k-1)/((n+1)*n) := by
  have hn₀ : n ≠ 0 := by linarith
  have hm₀ : n-1 ≠ 0 := by linarith
  have hp₀ : n+1 ≠ 0 := by linarith
  field_simp
  <;> ring

theorem state_gap_step (n k : ℕ) :
    stateGap n (k+2) - stateGap n (k+1) =
      2/((k:ℝ)+3) + 2/(3*(n:ℝ)*((n:ℝ)-1)) := by
  simp only [stateGap, harmonic, Nat.cast_add, Nat.cast_ofNat]
  ring

theorem state_gap_step_positive (n k : ℕ) (hn : 2 ≤ n) :
    0 < stateGap n (k+2) - stateGap n (k+1) := by
  rw [state_gap_step]
  have hnNat : 1 < n := by omega
  have hn' : (1:ℝ) < n := by exact_mod_cast hnNat
  have hnm : 0 < (n:ℝ)-1 := by linarith
  have hnp : 0 < (n:ℝ) := by linarith
  positivity

theorem boundary_step (k : ℕ) :
    boundaryGap (k+1) - boundaryGap k =
      2*(3*(k:ℝ)^2+14*(k:ℝ)+14) /
        (3*((k:ℝ)+2)*((k:ℝ)+3)*((k:ℝ)+4)) := by
  have h₂ : (k:ℝ)+2 ≠ 0 := by positivity
  have h₃ : (k:ℝ)+3 ≠ 0 := by positivity
  have h₄ : (k:ℝ)+4 ≠ 0 := by positivity
  simp only [boundaryGap, harmonic, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  field_simp
  <;> ring

theorem boundary_nonnegative (k : ℕ) : 0 ≤ boundaryGap k := by
  induction k with
  | zero => norm_num [boundaryGap, harmonic]
  | succ k ih =>
      have h : 0 < boundaryGap (k+1) - boundaryGap k := by
        rw [boundary_step]
        positivity
      linarith

/-- Every surviving sample count above one has a strict star-boundary bias. -/
theorem boundary_positive (k : ℕ) : 0 < boundaryGap (k+1) := by
  have h : 0 < boundaryGap (k+1) - boundaryGap k := by
    rw [boundary_step]
    positivity
  have h₀ := boundary_nonnegative k
  linarith

theorem weighted_boundary_positive {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (k : ι → ℕ) (hw : ∀ i, 0 ≤ w i)
    (hpos : ∃ i, 0 < w i ∧ 0 < k i) :
    0 < ∑ i, w i * boundaryGap (k i) := by
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (hw i) (boundary_nonnegative (k i))
  · obtain ⟨i, hi, hk⟩ := hpos
    refine ⟨i, Finset.mem_univ i, mul_pos hi ?_⟩
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [hj]
    exact boundary_positive j

private theorem evalCount_append (p q : List (ℕ × ℚ)) (x : ℝ) :
    evalCount (p ++ q) x = evalCount p x + evalCount q x := by
  induction p with
  | nil => simp [evalCount]
  | cons z p ih => simp [evalCount, ih, add_assoc]

private theorem evalCount_one (p : List (ℕ × ℚ)) :
    evalCount p 1 = ((p.map Prod.snd).sum : ℚ) := by
  induction p with
  | nil => simp [evalCount]
  | cons z p ih => simp [evalCount, ih]

theorem count_at_one (n k : ℕ) :
    countP (n+1) k 1 = if k = n+1 then 1 else 0 := by
  by_cases h : k = n+1
  · simp [countP, countRow, h, evalCount]
  · simp [countP, countRow, h, evalCount_append, evalCount_one, evalCount]

private theorem evalCount_continuous (p : List (ℕ × ℚ)) : Continuous (evalCount p) := by
  induction p with
  | nil => simp only [evalCount]; fun_prop
  | cons z p ih => simp only [evalCount]; fun_prop

theorem general_gap_continuous (m : ℕ) :
    Continuous (fun e : ℝ => generalGap m (1-e) (1-e)) := by
  unfold generalGap
  refine continuous_finsetSum _ (fun l _ => ?_)
  have harg : Continuous (fun e : ℝ => 1-e) := by fun_prop
  have hsum : Continuous (fun e : ℝ => ∑ k ∈ Finset.range (l + 2),
      countP (l + 1) k (1-e) * stateGap (l + 1) k) := by
    refine continuous_finsetSum _ (fun k _ => ?_)
    exact ((evalCount_continuous (countRow (l + 1) k)).comp harg).mul continuous_const
  exact ((evalCount_continuous (countRow m l)).comp harg).mul hsum

theorem general_gap_boundary (r : ℕ) :
    generalGap (r+2) 1 1 = boundaryGap (r+1) := by
  have hcollapse : generalGap (r+2) 1 1 = stateGap (r+3) (r+3) := by
    simp [generalGap, count_at_one, ite_mul, Finset.mem_range]
  rw [hcollapse]
  have h₂ : (r:ℝ)+2 ≠ 0 := by positivity
  have h₃ : (r:ℝ)+3 ≠ 0 := by positivity
  simp only [stateGap, boundaryGap, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hsub : (r : ℝ) + 3 - 1 = (r : ℝ) + 2 := by ring
  have hadd : (r : ℝ) + 1 + 2 = (r : ℝ) + 3 := by ring
  rw [hsub, hadd]
  field_simp [h₂, h₃]

/-- Arbitrarily many samples from A still admit positive finite branch lengths
with a strictly smaller BC score in the count-reduced model. -/
theorem arbitrary_samples_anomalous (r : ℕ) :
    ∃ a x : ℝ, 0 < a ∧ a < 1 ∧ 0 < x ∧ x < 1 ∧
      0 < generalGap (r+2) a x := by
  let f : ℝ → ℝ := fun e => generalGap (r+2) (1-e) (1-e)
  have hf : Continuous f := general_gap_continuous (r+2)
  have hf₀ : 0 < f 0 := by
    dsimp [f]
    simpa only [sub_zero, general_gap_boundary] using boundary_positive r
  have he : ∀ᶠ e in nhds (0:ℝ), 0 < f e :=
    Filter.Tendsto.eventually_const_lt hf₀ hf.continuousAt
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.mp he
  let e : ℝ := min (d/2) (1/2)
  have he₀ : 0 < e := by dsimp [e]; exact lt_min (by linarith) (by norm_num)
  have he₁ : e < 1 := by
    have h := min_le_right (d/2) (1/2:ℝ)
    dsimp [e]
    linarith
  have hed : e < d := by
    have h := min_le_left (d/2) (1/2:ℝ)
    dsimp [e]
    linarith
  have hg : 0 < f e := hball (by simpa [Real.dist_eq, abs_of_pos he₀] using hed)
  exact ⟨1-e, 1-e, by linarith, by linarith, by linarith, by linarith, hg⟩

end MultisampleAnomaly
