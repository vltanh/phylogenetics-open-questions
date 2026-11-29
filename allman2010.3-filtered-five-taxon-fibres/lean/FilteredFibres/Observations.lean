module

public import FilteredFibres.Algebra

@[expose] public section

namespace FilteredFibres

theorem data_ext (b d : Data) (hR : b.R = d.R) (hS : b.S = d.S)
    (hD : b.D = d.D) (hH : b.H = d.H) : b = d := by
  cases b
  cases d
  simp_all

theorem normalized_observed_ratio {p : Params} (hp : Interior p) (hs : Symmetric p)
    (i : Fin 10) :
    filtered p (pairPattern i) / filtered p (pairPattern 2) =
      amplitude (coords p) (patternClass i) / cross (coords p) := by
  simp only [filtered, informative_pair, ↓reduceIte]
  rw [div_div_div_cancel_right₀ (ne_of_gt (mass_pos hp))]
  rw [pruning_table p hs i, pruning_table p hs 2]
  rw [div_div_div_cancel_right₀ (by norm_num : (32 : ℝ) ≠ 0)]
  rfl

theorem data_eq_of_filtered_eq {p q : Params} (hp : Interior p) (hq : Interior q)
    (hps : Symmetric p) (hqs : Symmetric q) (heq : filtered p = filtered q) :
    data (coords p) = data (coords q) := by
  have hcp := ne_of_gt (cross_pos (coords_admissible hp))
  have hcq := ne_of_gt (cross_pos (coords_admissible hq))
  have hh (i : Fin 10) :
      amplitude (coords p) (patternClass i) / cross (coords p) =
        amplitude (coords q) (patternClass i) / cross (coords q) := by
    rw [← normalized_observed_ratio hp hps i, ← normalized_observed_ratio hq hqs i, heq]
  have h0 := hh 0
  have h1 := hh 1
  have h7 := hh 7
  have h9 := hh 9
  simp only [patternClass] at h0 h1 h7 h9
  rw [normalized_amplitudes _ hcp, normalized_amplitudes _ hcq] at h0 h1 h7 h9
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.head_cons] at h0 h1 h7 h9
  change (data (coords p)).S = (data (coords q)).S at h7
  change (data (coords p)).H - (data (coords p)).D =
    (data (coords q)).H - (data (coords q)).D at h9
  exact data_ext _ _ h1 h7 (by linarith only [h0, h9]) (by linarith only [h0, h9])

theorem filtered_eq_of_data_eq {p q : Params} (hp : Interior p) (hq : Interior q)
    (hps : Symmetric p) (hqs : Symmetric q) (heq : data (coords p) = data (coords q)) :
    filtered p = filtered q := by
  have hcp := ne_of_gt (cross_pos (coords_admissible hp))
  have hcq := ne_of_gt (cross_pos (coords_admissible hq))
  let k := cross (coords p) / cross (coords q)
  have hk : k ≠ 0 := div_ne_zero hcp hcq
  have hamp (i : Fin 5) : amplitude (coords p) i = k * amplitude (coords q) i := by
    have h : amplitude (coords p) i / cross (coords p) =
        amplitude (coords q) i / cross (coords q) := by
      rw [normalized_amplitudes _ hcp, normalized_amplitudes _ hcq, heq]
    calc
      _ = (amplitude (coords p) i / cross (coords p)) * cross (coords p) :=
        (div_mul_cancel₀ _ hcp).symm
      _ = (amplitude (coords q) i / cross (coords q)) * cross (coords p) := by rw [h]
      _ = _ := by dsimp [k]; ring
  apply probability_proportional hk hp hq
  intro z hz
  rcases informative_cases z hz with ⟨i, hi | hi⟩
  · rw [hi, pruning_table p hps i, pruning_table q hqs i, hamp]
    ring
  · rw [hi, probability_complement, probability_complement,
      pruning_table p hps i, pruning_table q hqs i, hamp]
    ring

theorem filtered_eq_iff_data_eq {p q : Params} (hp : Interior p) (hq : Interior q)
    (hps : Symmetric p) (hqs : Symmetric q) :
    filtered p = filtered q ↔ data (coords p) = data (coords q) :=
  ⟨data_eq_of_filtered_eq hp hq hps hqs, filtered_eq_of_data_eq hp hq hps hqs⟩

/-- A polynomial identity for the general seven-edge model. -/
theorem left_asymmetry_identity (p : Params) :
    probability p (pairPattern 2) - probability p (pairPattern 5) +
      probability p (pairPattern 3) - probability p (pairPattern 6) =
        -(p.a - p.b) * p.u * p.c * (1 - p.d * p.e) / 8 := by
  simp [probability, pairPattern, transition, Fintype.sum_bool]
  ring

theorem right_asymmetry_identity (p : Params) :
    probability p (pairPattern 2) - probability p (pairPattern 3) +
      probability p (pairPattern 5) - probability p (pairPattern 6) =
        -(p.d - p.e) * p.v * p.c * (1 - p.a * p.b) / 8 := by
  simp [probability, pairPattern, transition, Fintype.sum_bool]
  ring

theorem same_class_filtered (p : Params) (hs : Symmetric p) (i j : Fin 10)
    (hij : patternClass i = patternClass j) :
    filtered p (pairPattern i) = filtered p (pairPattern j) := by
  simp only [filtered, informative_pair, ↓reduceIte, pruning_table p hs i,
    pruning_table p hs j, hij]

/-- Exchange symmetry of the filtered observations cannot be mimicked by unequal cherry edges. -/
theorem symmetry_forced {p q : Params} (hp : Interior p) (hq : Interior q)
    (hs : Symmetric p) (heq : filtered p = filtered q) : Symmetric q := by
  have hm := ne_of_gt (mass_pos hq)
  have hprob (i j : Fin 10) (hij : patternClass i = patternClass j) :
      probability q (pairPattern i) = probability q (pairPattern j) := by
    have h := same_class_filtered p hs i j hij
    rw [heq] at h
    simp only [filtered, informative_pair, ↓reduceIte] at h
    exact (div_left_inj' hm).mp h
  have h25 := hprob 2 5 rfl
  have h36 := hprob 3 6 rfl
  have h23 := hprob 2 3 rfl
  have h56 := hprob 5 6 rfl
  have hl := left_asymmetry_identity q
  have hr := right_asymmetry_identity q
  rcases hq with ⟨ha, ha', hb, hb', hc, hc', hd, hd', he, he', hu, hu', hv, hv'⟩
  have hde : 0 < 1 - q.d * q.e := by
    nlinarith [mul_lt_mul_of_pos_left he' hd]
  have hab : 0 < 1 - q.a * q.b := by
    nlinarith [mul_lt_mul_of_pos_left hb' ha]
  have hl0 : (q.a - q.b) * (q.u * q.c * (1 - q.d * q.e)) = 0 := by
    rw [h25, h36] at hl
    nlinarith [hl]
  have hr0 : (q.d - q.e) * (q.v * q.c * (1 - q.a * q.b)) = 0 := by
    rw [h23, h56] at hr
    nlinarith [hr]
  have hl' := (mul_eq_zero.mp hl0).resolve_right (ne_of_gt (by positivity))
  have hr' := (mul_eq_zero.mp hr0).resolve_right (ne_of_gt (by positivity))
  exact ⟨by linarith, by linarith⟩

end FilteredFibres
