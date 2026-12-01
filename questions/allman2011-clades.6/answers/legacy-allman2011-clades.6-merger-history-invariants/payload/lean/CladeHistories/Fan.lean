import CladeHistories.Defs

namespace CladeHistories

 theorem pair_root_probability (b : ℕ) :
    pairRoot (b + 1) = 2 / (3 * ((b : ℚ) + 2)) := by
  induction b with
  | zero => norm_num [pairRoot]
  | succ b ih =>
    rw [pairRoot, ih]
    have hnum : ((b + 1 + 1).choose 2 : ℚ) = ((b : ℚ) + 2) * ((b : ℚ) + 1) / 2 := by
      rw [Nat.cast_choose_two]; push_cast; ring
    have hden : ((b + 1 + 3).choose 2 : ℚ) = ((b : ℚ) + 4) * ((b : ℚ) + 3) / 2 := by
      rw [Nat.cast_choose_two]; push_cast; ring
    rw [hnum, hden]
    push_cast
    have h2 : (b : ℚ) + 2 ≠ 0 := by positivity
    have h3 : (b : ℚ) + 3 ≠ 0 := by positivity
    have h4 : (b : ℚ) + 4 ≠ 0 := by positivity
    field_simp [h2, h3, h4]
    <;> ring

 theorem triple_root_probability (b : ℕ) :
    tripleRoot (b + 1) = 1 / (((b : ℚ) + 2) * ((b : ℚ) + 3)) := by
  induction b with
  | zero => norm_num [tripleRoot, pairRoot, Nat.choose]
  | succ b ih =>
    rw [tripleRoot, pair_root_probability, ih]
    have hnum : ((b + 1 + 1).choose 2 : ℚ) = ((b : ℚ) + 2) * ((b : ℚ) + 1) / 2 := by
      rw [Nat.cast_choose_two]; push_cast; ring
    have hden : ((b + 1 + 4).choose 2 : ℚ) = ((b : ℚ) + 5) * ((b : ℚ) + 4) / 2 := by
      rw [Nat.cast_choose_two]; push_cast; ring
    rw [hnum, hden]
    push_cast
    have h2 : (b : ℚ) + 2 ≠ 0 := by positivity
    have h3 : (b : ℚ) + 3 ≠ 0 := by positivity
    have h4 : (b : ℚ) + 4 ≠ 0 := by positivity
    have h5 : (b : ℚ) + 5 ≠ 0 := by positivity
    field_simp [h2, h3, h4, h5]
    <;> ring

 theorem stem_conditioning_table (m : ℕ) (theta alpha beta : ℚ)
    (hmass : theta + 3 * alpha + 3 * beta = 1) :
    cladeContrasts (stemCladeMean m theta alpha beta) = fanContrasts m 1 theta := by
  funext i
  fin_cases i <;>
    simp [cladeContrasts, stemCladeMean, stemCladeTable, fanContrasts,
      noStemContrasts, mergedStemContrasts]
  all_goals nlinarith [hmass]

 theorem entrance_conditioning_table (u v : ℚ) (background h : Fin 6 → ℚ)
    (hbg : background 0 = background 1 ∧ background 2 = background 3 ∧
      background 4 = background 5) :
    cladeContrasts (entranceClades u v background h) =
      fun i => (u - v) * cladeContrasts h i := by
  rcases hbg with ⟨h01,h23,h45⟩
  funext i
  fin_cases i <;> simp [cladeContrasts, entranceClades, swapChannels, h01, h23, h45] <;> ring

 theorem fan_conditioning_bridge (m : ℕ) (theta alpha beta u v : ℚ)
    (background : Fin 6 → ℚ)
    (hmass : theta + 3 * alpha + 3 * beta = 1)
    (hbg : background 0 = background 1 ∧ background 2 = background 3 ∧
      background 4 = background 5) :
    cladeContrasts (entranceClades u v background (stemCladeMean m theta alpha beta)) =
      fanContrasts m (u - v) theta := by
  rw [entrance_conditioning_table u v background _ hbg, stem_conditioning_table m theta alpha beta hmass]
  funext i
  simp [fanContrasts]

 theorem fan_closed_form (b : ℕ) (delta theta : ℚ) :
    fanContrasts (b + 1) delta theta =
      ![delta * (2/3 + ((b : ℚ) + 1) * theta / (3 * ((b : ℚ) + 3))),
        delta * (1/3 - ((b : ℚ) + 1) * theta / (3 * ((b : ℚ) + 3))),
        delta * theta * (2 * (b : ℚ) + 1) / (3 * ((b : ℚ) + 2) * ((b : ℚ) + 3))] := by
  have h2 : (b : ℚ) + 2 ≠ 0 := by positivity
  have h3 : (b : ℚ) + 3 ≠ 0 := by positivity
  funext i
  fin_cases i <;>
    simp [fanContrasts, noStemContrasts, mergedStemContrasts,
      pair_root_probability, triple_root_probability]
  all_goals field_simp [h2, h3] <;> ring_nf <;> simp_all

 theorem fan_linear_invariant (b : ℕ) (delta theta : ℚ) :
    (2 * (b : ℚ) + 1) *
        (fanContrasts (b + 1) delta theta 0 - 2 * fanContrasts (b + 1) delta theta 1) -
      3 * ((b : ℚ) + 1) * ((b : ℚ) + 2) * fanContrasts (b + 1) delta theta 2 = 0 := by
  rw [fan_closed_form]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
  have h2 : (b : ℚ) + 2 ≠ 0 := by positivity
  have h3 : (b : ℚ) + 3 ≠ 0 := by positivity
  field_simp [h2, h3]
  <;> ring

 theorem fan_asymmetry_recovery (m : ℕ) (delta theta : ℚ) :
    fanContrasts m delta theta 0 + fanContrasts m delta theta 1 = delta := by
  simp [fanContrasts, noStemContrasts, mergedStemContrasts]
  ring

 theorem fan_survival_recovery (b : ℕ) (delta theta : ℚ) :
    3 * ((b : ℚ) + 2) * ((b : ℚ) + 3) * fanContrasts (b + 1) delta theta 2 =
      (2 * (b : ℚ) + 1) * delta * theta := by
  rw [fan_closed_form]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
  have h2 : (b : ℚ) + 2 ≠ 0 := by positivity
  have h3 : (b : ℚ) + 3 ≠ 0 := by positivity
  field_simp [h2, h3]
  <;> ring

 theorem fan_identifies_parameters (b : ℕ) (delta theta delta' theta' : ℚ)
    (hdelta : delta ≠ 0)
    (heq : fanContrasts (b + 1) delta theta = fanContrasts (b + 1) delta' theta') :
    delta = delta' ∧ theta = theta' := by
  have hd : delta = delta' := by
    calc
      delta = fanContrasts (b + 1) delta theta 0 + fanContrasts (b + 1) delta theta 1 :=
        (fan_asymmetry_recovery (b + 1) delta theta).symm
      _ = fanContrasts (b + 1) delta' theta' 0 + fanContrasts (b + 1) delta' theta' 1 := by rw [heq]
      _ = delta' := fan_asymmetry_recovery (b + 1) delta' theta'
  refine ⟨hd, ?_⟩
  have hp : ((2 * (b : ℚ) + 1) * delta) * theta =
      ((2 * (b : ℚ) + 1) * delta) * theta' := by
    calc
      _ = 3 * ((b : ℚ) + 2) * ((b : ℚ) + 3) * fanContrasts (b + 1) delta theta 2 :=
        (fan_survival_recovery b delta theta).symm
      _ = 3 * ((b : ℚ) + 2) * ((b : ℚ) + 3) * fanContrasts (b + 1) delta' theta' 2 := by rw [heq]
      _ = (2 * (b : ℚ) + 1) * delta' * theta' := fan_survival_recovery b delta' theta'
      _ = _ := by rw [← hd]
  exact mul_left_cancel₀ (mul_ne_zero (by positivity) hdelta) hp

/-- These are all linear relations in the three-contrast projection. -/
 theorem fan_all_linear_relations (b : ℕ) (a c d : ℚ) :
    (∀ delta theta : ℚ,
      a * fanContrasts (b + 1) delta theta 0 +
      c * fanContrasts (b + 1) delta theta 1 +
      d * fanContrasts (b + 1) delta theta 2 = 0) ↔
      c = -2 * a ∧ (2 * (b : ℚ) + 1) * d = -3 * ((b : ℚ) + 1) * ((b : ℚ) + 2) * a := by
  have h2 : (b : ℚ) + 2 ≠ 0 := by positivity
  have h3 : (b : ℚ) + 3 ≠ 0 := by positivity
  constructor
  · intro h
    have h0 := h 1 0
    have h1 := h 1 1
    rw [fan_closed_form] at h0 h1
    norm_num at h0
    have hc : c = -2 * a := by linarith
    refine ⟨hc, ?_⟩
    rw [hc] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ] at h1
    field_simp [h2, h3] at h1
    nlinarith
  · rintro ⟨hc, hd⟩ delta theta
    have ht : 2 * (b : ℚ) + 1 ≠ 0 := by positivity
    have hi := fan_linear_invariant b delta theta
    have hz : (2 * (b : ℚ) + 1) *
        (a * fanContrasts (b + 1) delta theta 0 +
         c * fanContrasts (b + 1) delta theta 1 +
         d * fanContrasts (b + 1) delta theta 2) = 0 := by
      rw [hc]
      linear_combination a * hi + fanContrasts (b + 1) delta theta 2 * hd
    exact (mul_eq_zero.mp hz).resolve_left ht

 theorem balanced_four_fan (delta theta : ℚ) :
    fanContrasts 0 delta theta 0 - 2 * fanContrasts 0 delta theta 1 = 0 := by
  norm_num [fanContrasts, noStemContrasts, mergedStemContrasts, pairRoot]
  ring

end CladeHistories
