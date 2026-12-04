module

public import LogDetInterval.Flows

@[expose] public section

namespace LogDetInterval

open scoped BigOperators

variable {n : ℕ}

theorem weighted_harmonic {p : State n → ℝ} (hp : PositiveDistribution p) (i j : State n)
    (x : ℝ) : harmonic p i j * (pairWeight p i j * x) = x := by
  rw [← mul_assoc, harmonic_mul_pairWeight hp, one_mul]

theorem flow_count_bounds {p : State n → ℝ} {lo hi : ℝ} {s : Flow n}
    (hp : PositiveDistribution p) (hs : SymmetricFlow s) (extrema : PairExtrema p lo hi) :
    flowLength p s * lo ≤ flowCount s ∧ flowCount s ≤ flowLength p s * hi := by
  have h (i j : State n) : lo * (pairWeight p i j * s i j) ≤ s i j ∧
      s i j ≤ hi * (pairWeight p i j * s i j) := by
    by_cases he : i = j
    · subst j
      simp [hs.2.2]
    · obtain ⟨hl, hu⟩ := harmonic_bounds extrema he
      have pos := mul_nonneg (pairWeight_pos hp i j).le (hs.2.1 i j)
      have h₁ := mul_le_mul_of_nonneg_right hl pos
      have h₂ := mul_le_mul_of_nonneg_right hu pos
      rw [weighted_harmonic hp] at h₁ h₂
      exact ⟨h₁, h₂⟩
  constructor
  · rw [mul_comm (flowLength p s), flowLength, flowCount]
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (h i j).1
  · rw [mul_comm (flowLength p s), flowLength, flowCount]
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (h i j).2

noncomputable def singlePair (i j : State n) (v : ℝ) : Flow n :=
  fun a b => (if a = i then if b = j then v else 0 else 0) +
    (if a = j then if b = i then v else 0 else 0)

theorem singlePair_sym (i j : State n) (hne : i ≠ j) {v : ℝ} (hv : 0 ≤ v) :
    SymmetricFlow (singlePair i j v) := by
  constructor
  · intro a b
    by_cases h₁ : a = i <;> by_cases h₂ : a = j <;> by_cases h₃ : b = i <;> by_cases h₄ : b = j <;>
      simp [singlePair, h₁, h₂, h₃, h₄, hne, Ne.symm hne, add_comm]
  constructor
  · intro a b
    unfold singlePair
    positivity
  · intro a
    by_cases h₁ : a = i
    · subst a
      simp [singlePair, hne]
    · simp [singlePair, h₁]

theorem singlePair_counts {p : State n → ℝ} (hp : PositiveDistribution p) (i j : State n) (d : ℝ) :
    let s := singlePair i j (d / 2 / pairWeight p i j)
    flowLength p s = d ∧ flowCount s = d * harmonic p i j := by
  let v := d / 2 / pairWeight p i j
  have hs (f : State n → State n → ℝ) :
      (∑ a, ∑ b, f a b * singlePair i j v a b) = f i j * v + f j i * v := by
    simp [singlePair, mul_add, mul_ite, Finset.sum_add_distrib]
  change flowLength p (singlePair i j v) = d ∧ flowCount (singlePair i j v) = d * harmonic p i j
  have hw := pairWeight_pos hp i j
  have hcomm : pairWeight p j i = pairWeight p i j := by simp [pairWeight, add_comm]
  have aux : pairWeight p i j * v = d / 2 := by
    dsimp [v]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hw.ne']
  constructor
  · unfold flowLength
    rw [hs, hcomm, aux]
    ring
  · unfold flowCount
    have hc := hs (fun _ _ => 1)
    simp only [one_mul] at hc
    rw [hc]
    have hv := weighted_harmonic hp i j (v + v)
    have hwv : pairWeight p i j * (v + v) = d := by
      rw [mul_add]
      rw [aux]
      ring
    rw [hwv] at hv
    simpa [mul_comm] using hv.symm

noncomputable def blend (a b : ℝ) (s t : Flow n) : Flow n :=
  fun i j => a * s i j + b * t i j

theorem blend_sym {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {s t : Flow n}
    (hs : SymmetricFlow s) (ht : SymmetricFlow t) : SymmetricFlow (blend a b s t) :=
  ⟨fun i j => by simp only [blend, hs.1 i j, ht.1 i j],
    fun i j => add_nonneg (mul_nonneg ha (hs.2.1 i j)) (mul_nonneg hb (ht.2.1 i j)),
    fun i => by simp [blend, hs.2.2, ht.2.2]⟩

theorem blend_counts (p : State n → ℝ) (a b : ℝ) (s t : Flow n) :
    flowLength p (blend a b s t) = a * flowLength p s + b * flowLength p t ∧
    flowCount (blend a b s t) = a * flowCount s + b * flowCount t := by
  simp [flowLength, flowCount, blend, mul_add, mul_left_comm, Finset.sum_add_distrib, Finset.mul_sum]

theorem flow_attain {p : State n → ℝ} {lo hi d c : ℝ}
    (hp : PositiveDistribution p) (ex : PairExtrema p lo hi)
    (hd : 0 ≤ d) (hl : d * lo ≤ c) (hu : c ≤ d * hi) :
    ∃ s : Flow n, SymmetricFlow s ∧ flowLength p s = d ∧ flowCount s = c := by
  obtain ⟨i, j, hij, ih⟩ := ex.2.1
  obtain ⟨k, l, hkl, kh⟩ := ex.2.2
  let s := singlePair i j (d / 2 / pairWeight p i j)
  let t := singlePair k l (d / 2 / pairWeight p k l)
  have ss : SymmetricFlow s := singlePair_sym i j hij.ne
    (div_nonneg (div_nonneg hd (by norm_num)) (pairWeight_pos hp i j).le)
  have ts : SymmetricFlow t := singlePair_sym k l hkl.ne
    (div_nonneg (div_nonneg hd (by norm_num)) (pairWeight_pos hp k l).le)
  have sl : flowLength p s = d ∧ flowCount s = d * lo := by simpa [s, ih] using singlePair_counts hp i j d
  have tl : flowLength p t = d ∧ flowCount t = d * hi := by simpa [t, kh] using singlePair_counts hp k l d
  by_cases he : d * lo = d * hi
  · exact ⟨s, ss, sl.1, sl.2.trans (le_antisymm hl (hu.trans_eq he.symm))⟩
  · have gap : 0 < d * hi - d * lo := sub_pos.mpr (lt_of_le_of_ne (hl.trans hu) he)
    let a := (d * hi - c) / (d * hi - d * lo)
    let b := 1 - a
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hu) gap.le
    have hb : 0 ≤ b := sub_nonneg.mpr ((div_le_one gap).2 (sub_le_sub_left hl _))
    have hmul : a * (d * hi - d * lo) = d * hi - c := div_mul_cancel₀ _ gap.ne'
    refine ⟨blend a b s t, blend_sym ha hb ss ts, ?_, ?_⟩
    · rw [(blend_counts p a b s t).1, sl.1, tl.1]
      dsimp [b]
      ring
    · rw [(blend_counts p a b s t).2, sl.2, tl.2]
      dsimp [b]
      linarith only [hmul]

private theorem positive_length {p : State n → ℝ} {s : Flow n}
    (hp : PositiveDistribution p) (hs : SymmetricFlow s)
    (i j : State n) (hij : 0 < s i j) : 0 < flowLength p s := by
  apply Finset.sum_pos'
  · intro a _
    exact Finset.sum_nonneg fun b _ => mul_nonneg (pairWeight_pos hp a b).le (hs.2.1 a b)
  · exact ⟨i, Finset.mem_univ _, Finset.sum_pos'
      (fun b _ => mul_nonneg (pairWeight_pos hp i b).le (hs.2.1 i b))
      ⟨j, Finset.mem_univ _, mul_pos (pairWeight_pos hp i j) hij⟩⟩

theorem flow_count_strict_bounds {p : State n → ℝ} {lo hi : ℝ} {s : Flow n}
    (hp : PositiveDistribution p) (hs : SymmetricFlow s) (extrema : PairExtrema p lo hi)
    (hpos : ∀ i j, i ≠ j → 0 < s i j) (hgap : lo < hi) :
    flowLength p s * lo < flowCount s ∧ flowCount s < flowLength p s * hi := by
  let w := fun i j => pairWeight p i j * s i j
  have bounds (i j : State n) : lo * w i j ≤ s i j ∧ s i j ≤ hi * w i j := by
    by_cases he : i = j
    · subst j
      simp [w, hs.2.2]
    · have pos := mul_nonneg (pairWeight_pos hp i j).le (hs.2.1 i j)
      have ⟨hl, hu⟩ := harmonic_bounds extrema he
      rw [← weighted_harmonic hp i j (s i j)]
      exact ⟨mul_le_mul_of_nonneg_right hl pos, mul_le_mul_of_nonneg_right hu pos⟩
  have strict (i j : State n) (hne : i ≠ j) (a b : ℝ) (hab : a < b) :
      a * w i j < b * w i j := mul_lt_mul_of_pos_right hab (mul_pos (pairWeight_pos hp i j) (hpos i j hne))
  constructor
  · obtain ⟨i, j, ij, hj⟩ := extrema.2.2
    have h := strict i j ij.ne lo hi hgap
    rw [← hj, weighted_harmonic hp] at h
    rw [mul_comm (flowLength p s), flowLength, flowCount]
    simp only [Finset.mul_sum]
    exact Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum fun b _ => (bounds a b).1)
      ⟨i, Finset.mem_univ _, Finset.sum_lt_sum (fun b _ => (bounds i b).1)
        ⟨j, Finset.mem_univ _, h⟩⟩
  · obtain ⟨i, j, ij, hj⟩ := extrema.2.1
    have h := strict i j ij.ne lo hi hgap
    rw [← hj, weighted_harmonic hp] at h
    rw [mul_comm (flowLength p s), flowLength, flowCount]
    simp only [Finset.mul_sum]
    exact Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum fun b _ => (bounds a b).2)
      ⟨i, Finset.mem_univ _, Finset.sum_lt_sum (fun b _ => (bounds i b).2)
        ⟨j, Finset.mem_univ _, h⟩⟩

theorem flow_length_pos_of_extrema {p : State n → ℝ} {lo hi : ℝ} {s : Flow n}
    (hp : PositiveDistribution p) (hs : SymmetricFlow s) (extrema : PairExtrema p lo hi)
    (hpos : ∀ i j, i ≠ j → 0 < s i j) : 0 < flowLength p s := by
  obtain ⟨i, j, hij, _⟩ := extrema.2.1
  exact positive_length hp hs i j (hpos i j hij.ne)

theorem flow_attain_strict {p : State n → ℝ} {lo hi d c : ℝ}
    (hp : PositiveDistribution p) (ex : PairExtrema p lo hi)
    (hd : 0 < d) (hc : (lo = hi ∧ c = d * lo) ∨ (d * lo < c ∧ c < d * hi)) :
    ∃ s : Flow n, SymmetricFlow s ∧ (∀ i j, i ≠ j → 0 < s i j) ∧
      flowLength p s = d ∧ flowCount s = c := by
  let uniform : Flow n := fun i j => if i = j then 0 else 1
  have unif : SymmetricFlow uniform :=
    ⟨fun i j => by simp [uniform, eq_comm], fun i j => by unfold uniform; positivity,
      fun i => by simp [uniform]⟩
  have upos (i j : State n) (hne : i ≠ j) : 0 < uniform i j := by simp [uniform, hne]
  let d₀ := flowLength p uniform
  have d₀pos : 0 < d₀ := flow_length_pos_of_extrema hp unif ex upos
  let base := blend (d / d₀) 0 uniform uniform
  have baseSym := blend_sym (div_nonneg hd.le d₀pos.le) le_rfl unif unif
  have basePos (i j : State n) (hne : i ≠ j) : 0 < base i j := by
    simpa [base, blend] using mul_pos (div_pos hd d₀pos) (upos i j hne)
  have baseD : flowLength p base = d := by
    unfold base
    rw [(blend_counts p _ _ _ _).1, zero_mul, add_zero]
    exact div_mul_cancel₀ d d₀pos.ne'
  let c₀ := flowCount base
  have baseBounds : d * lo ≤ c₀ ∧ c₀ ≤ d * hi := by
    have h := flow_count_bounds (s := base) hp baseSym ex
    rw [baseD] at h
    exact h
  have interpolate (x a : ℝ) (ha : 0 < a) (ha' : a ≤ 1)
      (hx : d * lo ≤ x ∧ x ≤ d * hi) (he : a * c₀ + (1 - a) * x = c) :
      ∃ s : Flow n, SymmetricFlow s ∧ (∀ i j, i ≠ j → 0 < s i j) ∧
        flowLength p s = d ∧ flowCount s = c := by
    obtain ⟨s, hs, hD, hC⟩ := flow_attain hp ex hd.le hx.1 hx.2
    refine ⟨blend a (1 - a) base s, blend_sym ha.le (sub_nonneg.mpr ha') baseSym hs, ?_, ?_, ?_⟩
    · intro i j hne
      exact add_pos_of_pos_of_nonneg (mul_pos ha (basePos i j hne))
        (mul_nonneg (sub_nonneg.mpr ha') (hs.2.1 i j))
    · rw [(blend_counts p _ _ _ _).1, baseD, hD]
      ring
    · rw [(blend_counts p _ _ _ _).2, hC]
      exact he
  rcases hc with hc | hc
  · exact ⟨base, baseSym, basePos, baseD, le_antisymm
      (by simpa [hc.1, hc.2] using baseBounds.2) (by simpa [hc.2] using baseBounds.1)⟩
  · by_cases hge : c₀ ≤ c
    · have hspan : 0 < d * hi - c₀ := sub_pos.mpr (hge.trans_lt hc.2)
      let a := (d * hi - c) / (d * hi - c₀)
      refine interpolate (d * hi) a (div_pos (sub_pos.mpr hc.2) hspan)
        ((div_le_one hspan).mpr (sub_le_sub_left hge _)) ⟨hc.1.le.trans hc.2.le, le_rfl⟩ ?_
      have hm : a * (d * hi - c₀) = d * hi - c := div_mul_cancel₀ _ hspan.ne'
      linarith only [hm]
    · have hge' : c < c₀ := lt_of_not_ge hge
      have hspan : 0 < c₀ - d * lo := sub_pos.mpr (hc.1.trans hge')
      let a := (c - d * lo) / (c₀ - d * lo)
      refine interpolate (d * lo) a (div_pos (sub_pos.mpr hc.1) hspan)
        ((div_le_one hspan).mpr (sub_le_sub_right hge'.le _)) ⟨le_rfl, hc.1.le.trans hc.2.le⟩ ?_
      have hm : a * (c₀ - d * lo) = c - d * lo := div_mul_cancel₀ _ hspan.ne'
      linarith only [hm]

end LogDetInterval
