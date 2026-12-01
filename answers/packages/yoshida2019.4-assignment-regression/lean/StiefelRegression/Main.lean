import StiefelRegression.Exchange

namespace StiefelRegression

open Finset

variable {R C I : Type*} [Fintype R] [Fintype C] [Fintype I]

theorem shifted_weight (A : R → C → ℝ) (y : C → ℝ) (f : Matching R C) :
    weight (shifted A y) f = weight A f - ∑ i, y (f i) := by
  simp [weight, shifted, Finset.sum_sub_distrib]

/-- The common additive offset in a tropical circuit.  `hs` says that f
uses all columns of the circuit except j. -/
theorem circuit_term_shift (A : R → C → ℝ) (y : C → ℝ)
    (f : Matching R C) (j : C) (total : ℝ)
    (hs : (∑ i, y (f i)) + y j = total) :
    weight A f + y j = weight (shifted A y) f + total := by
  rw [shifted_weight]
  linarith

theorem lossBound_iff_distance_le [Nonempty C] (x y : C → ℝ) (t : ℝ) :
    LossBound x y t ↔ tropicalDistance x y ≤ t := by
  classical
  simp only [tropicalDistance, Finset.sup'_le_iff, Finset.mem_univ, true_implies]
  exact ⟨fun h p => h p.1 p.2, fun h j k => h (j, k)⟩

theorem distance_nonneg [Nonempty C] (x y : C → ℝ) :
    0 ≤ tropicalDistance x y := by
  classical
  let j : C := Classical.choice inferInstance
  have h := (lossBound_iff_distance_le x y (tropicalDistance x y)).mpr le_rfl j j
  linarith

theorem regression_iff_distance [Nonempty C] (x : I → C → ℝ) (q : ℝ) :
    RegressionFeasible (R := R) x q ↔ DistanceRegression (R := R) x q := by
  constructor
  · rintro ⟨A, y, t, hy, ht, hq⟩
    refine ⟨A, y, hy, le_trans ?_ hq⟩
    exact Finset.sum_le_sum (fun i _ => (lossBound_iff_distance_le _ _ _).mp (ht i))
  · rintro ⟨A, y, hy, hq⟩
    exact ⟨A, y, fun i => tropicalDistance (x i) (y i), hy,
      fun i => (lossBound_iff_distance_le _ _ _).mpr le_rfl, hq⟩

/-- Exact finite union of assignment branches.  This theorem is
unconditional and contains the actual Stiefel circuit and distance
constraints, rather than a surrogate regression objective. -/
theorem regression_iff_branch [Nonempty (Matching R C)]
    (x : I → C → ℝ) (q : ℝ) :
    RegressionFeasible (R := R) x q ↔ BranchFeasible (R := R) x q := by
  classical
  constructor
  · rintro ⟨A, y, t, hy, ht, hq⟩
    have hcover : ∀ i j, ∃ f, Uses f j ∧ IsMaximum (shifted A (y i)) f := by
      intro i
      exact (circuit_iff_loopFree _).mp (hy i)
    choose F huses hmax using hcover
    exact ⟨F, A, y, t, huses, hmax, ht, hq⟩
  · rintro ⟨F, A, y, t, huses, hmax, ht, hq⟩
    refine ⟨A, y, t, ?_, ht, hq⟩
    intro i
    exact (circuit_iff_loopFree _).mpr (fun j => ⟨F i j, huses i j, hmax i j⟩)

/-- The elementary weak-duality inequality for rectangular assignment. -/
theorem weak_duality (w : R → C → ℝ) (a : R → ℝ) (b : C → ℝ)
    (hd : DualFeasible w a b) (f : Matching R C) :
    weight w f ≤ DualValue a b := by
  classical
  have himage : (∑ j ∈ (Finset.univ : Finset R).image f, b j) = ∑ i, b (f i) := by
    exact Finset.sum_image (fun i _ k _ h => f.injective h)
  have hsub : (∑ i, b (f i)) ≤ ∑ j, b j := by
    rw [← himage]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => hd.1 j)
  calc
    weight w f ≤ ∑ i, (a i + b (f i)) := Finset.sum_le_sum (fun i _ => hd.2 i (f i))
    _ = (∑ i, a i) + ∑ i, b (f i) := Finset.sum_add_distrib
    _ ≤ DualValue a b := by
      exact add_le_add_right hsub _

/-- Soundness does not require an assignment-duality assumption. -/
theorem dualCertificate_sound (w : R → C → ℝ)
    (hc : DualCertificate w) : LoopFree w := by
  rcases hc with ⟨a, b, F, hd, huses, hval⟩
  intro j
  refine ⟨F j, huses j, fun g => ?_⟩
  rw [hval j]
  exact weak_duality w a b hd g

/-- Completeness explicitly assumes the standard rectangular-assignment
strong-duality theorem.  The hypothesis is also explicit in the paper. -/
theorem dualCertificate_iff (w : R → C → ℝ) (hduality : AssignmentDuality w) :
    DualCertificate w ↔ LoopFree w := by
  classical
  refine ⟨dualCertificate_sound w, ?_⟩
  intro hl
  rcases hduality with ⟨a, b, f₀, hd, hval₀⟩
  choose F huses hmax using hl
  refine ⟨a, b, F, hd, huses, fun j => le_antisymm (weak_duality w a b hd (F j)) ?_⟩
  rw [← hval₀]
  exact hmax j f₀

/-- Actual one-hot Boolean selectors are equivalent to embedding-valued
dual certificates.  In particular there is no implicit Plücker-minor
enumeration in this encoding. -/
theorem indicator_iff_dualCertificate (w : R → C → ℝ) :
    IndicatorCertificate w ↔ DualCertificate w := by
  classical
  constructor
  · rintro ⟨a, b, z, s, hd, hsel, hs, hv⟩
    have hex : ∀ j i, ∃ k, z j i k = true := fun j i => ((hsel j).1 i).exists
    choose f hf using hex
    have hfi : ∀ j, Function.Injective (f j) := by
      intro j i k heq
      exact (hsel j).2.1 (f j i) i k (hf j i) (by simpa [heq] using hf j k)
    let F : C → Matching R C := fun j => ⟨f j, hfi j⟩
    refine ⟨a, b, F, hd, ?_, ?_⟩
    · intro j
      obtain ⟨i, hi⟩ := (hsel j).2.2
      obtain ⟨k, hk, huniq⟩ := (hsel j).1 i
      exact ⟨i, (huniq _ (hf j i)).trans (huniq _ hi).symm⟩
    · intro j
      calc
        weight w (F j) = ∑ i, s j i := by
          apply Finset.sum_congr rfl
          intro i hi
          exact (hs j i (f j i) (hf j i)).symm
        _ = DualValue a b := hv j
  · rintro ⟨a, b, F, hd, huses, hv⟩
    let z : C → R → C → Bool := fun j i k => decide (F j i = k)
    let s : C → R → ℝ := fun j i => w i (F j i)
    refine ⟨a, b, z, s, hd, ?_, ?_, hv⟩
    · intro j
      refine ⟨?_, ?_, ?_⟩
      · intro i
        refine ⟨F j i, by simp [z], ?_⟩
        intro k hk
        simpa [z, eq_comm] using hk
      · intro k i l hi hl
        apply (F j).injective
        have hi' : F j i = k := by simpa [z] using hi
        have hl' : F j l = k := by simpa [z] using hl
        exact hi'.trans hl'.symm
      · obtain ⟨i, hi⟩ := huses j
        exact ⟨i, by simp [z, hi]⟩
    · intro j i k hz
      have heq : F j i = k := by simpa [z] using hz
      simp [s, heq]

theorem indicator_iff_circuit [Nonempty (Matching R C)]
    (w : R → C → ℝ) (hduality : AssignmentDuality w) :
    IndicatorCertificate w ↔ CircuitCondition w := by
  rw [indicator_iff_dualCertificate, dualCertificate_iff w hduality, circuit_iff_loopFree]

/-- Exact polynomial-size indicator formulation, with classical assignment
strong duality explicit as the sole background hypothesis. -/
theorem regression_iff_indicator [Nonempty (Matching R C)]
    (hduality : ∀ w : R → C → ℝ, AssignmentDuality w)
    (x : I → C → ℝ) (q : ℝ) :
    RegressionFeasible (R := R) x q ↔ IndicatorRegression (R := R) x q := by
  constructor
  · rintro ⟨A, y, t, hy, ht, hq⟩
    refine ⟨A, y, t, ?_, ht, hq⟩
    intro i
    exact (indicator_iff_circuit _ (hduality _)).mpr (hy i)
  · rintro ⟨A, y, t, hy, ht, hq⟩
    refine ⟨A, y, t, ?_, ht, hq⟩
    intro i
    exact (indicator_iff_circuit _ (hduality _)).mp (hy i)

/-- A feasible indicator model always supplies a genuine upper bound,
even without invoking the completeness background theorem. -/
theorem indicatorRegression_sound [Nonempty (Matching R C)]
    (x : I → C → ℝ) (q : ℝ) (h : IndicatorRegression (R := R) x q) :
    RegressionFeasible (R := R) x q := by
  rcases h with ⟨A, y, t, hy, ht, hq⟩
  refine ⟨A, y, t, ?_, ht, hq⟩
  intro i
  exact (circuit_iff_loopFree _).mpr
    (dualCertificate_sound _ ((indicator_iff_dualCertificate _).mp (hy i)))

/-- Replacing one used column by an unused column preserves injectivity. -/
private noncomputable def replaceColumn (f : Matching R C) (i₀ : R) (j : C)
    (hj : ¬ Uses f j) : Matching R C := by
  classical
  refine ⟨fun i => if i = i₀ then j else f i, ?_⟩
  intro i k h
  by_cases hi : i = i₀ <;> by_cases hk : k = i₀
  · exact hi.trans hk.symm
  · have h' : j = f k := by simpa [hi, hk] using h
    exact False.elim (hj ⟨k, h'.symm⟩)
  · have h' : f i = j := by simpa [hi, hk] using h
    exact False.elim (hj ⟨i, h'⟩)
  · exact f.injective (by simpa [hi, hk] using h)

theorem constant_row_loopFree [Nonempty (Matching R C)]
    (w : R → C → ℝ) (i₀ : R) (c : ℝ) (hc : ∀ j, w i₀ j = c) :
    LoopFree w := by
  classical
  obtain ⟨f, hf⟩ := exists_maximum w
  intro j
  by_cases hj : Uses f j
  · exact ⟨f, hj, hf⟩
  · let g := replaceColumn f i₀ j hj
    have hweight : weight w g = weight w f := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases heq : i = i₀
      · subst i
        simp [g, replaceColumn, hc]
      · change w i (if i = i₀ then j else f i) = w i (f i)
        simp [heq]
    exact ⟨g, ⟨i₀, by
      change (if i₀ = i₀ then j else f i₀) = j
      simp⟩,
      fun h => by rw [hweight]; exact hf h⟩

/-- A row of a finite presentation is in the actual Stiefel space.  This
classical fact is reproved here to certify nonemptiness of regression. -/
theorem row_mem_stiefel [Nonempty (Matching R C)] (A : R → C → ℝ) (i₀ : R) :
    InStiefel A (A i₀) := by
  apply (circuit_iff_loopFree _).mpr
  exact constant_row_loopFree (shifted A (A i₀)) i₀ 0 (by intro j; simp [shifted])

theorem regression_has_finite_bound [Nonempty R] [Nonempty C]
    [Nonempty (Matching R C)] (x : I → C → ℝ) :
    RegressionFeasible (R := R) x (∑ i, tropicalDistance (x i) (fun _ => 0)) := by
  classical
  let i₀ : R := Classical.choice inferInstance
  apply (regression_iff_distance x _).mpr
  exact ⟨fun _ _ => 0, fun _ _ => 0,
    fun _ => row_mem_stiefel (fun _ _ => 0) i₀, le_rfl⟩

theorem selector_assignment_count (m r e : ℕ) :
    Fintype.card (Fin m → Fin e → Fin r → Fin e → Bool) = 2 ^ (m * e * r * e) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  simp only [← pow_mul]
  congr 1
  ring

end StiefelRegression
