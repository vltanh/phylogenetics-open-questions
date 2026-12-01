import StiefelRegression.Main

/-!
Exact completion of extended Stiefel presentations on every bounded box.
No limiting or generic-position assumption is used. Missing entries are
represented by a support predicate, and every formal sparse presentation
has a supported row-complete matching when rank validity is needed.
-/

namespace StiefelRegression

open Finset

variable {R C I : Type*} [Fintype R] [Fintype C] [Fintype I]

private def SparseReach (f g : Matching R C) (i₀ i : R) : Prop :=
  Relation.ReflTransGen (fun a b => f a = g b) i₀ i

/-- Alternating switches retain the support of a sparse presentation. -/
theorem alternating_switch_supported (support : R → C → Prop)
    (w : R → C → ℝ) (f g : Matching R C)
    (hf : Supported support f) (hg : Supported support g)
    (i₀ : R) (hnot : ¬ Uses f (g i₀)) :
    ∃ f' g' : Matching R C,
      Supported support f' ∧ Supported support g' ∧
      Within f f' (g i₀) ∧ Uses f' (g i₀) ∧
        weight w f' + weight w g' = weight w f + weight w g := by
  classical
  let S : R → Prop := SparseReach f g i₀
  have hs₀ : S i₀ := Relation.ReflTransGen.refl
  have predecessor {i : R} (hi : S i) :
      i = i₀ ∨ ∃ k, S k ∧ f k = g i := hi.cases_tail
  have forward {i k : R} (hi : S i) (h : f i = g k) : S k := hi.tail h
  have backward {i k : R} (hi : S i) (h : g i = f k) : S k := by
    rcases predecessor hi with heq | ⟨p, hp, heq⟩
    · subst i
      exact False.elim (hnot ⟨k, h.symm⟩)
    · have hpk : p = k := f.injective (heq.trans h)
      simpa [hpk] using hp
  let f' : Matching R C :=
    ⟨fun i => if S i then g i else f i, by
      intro i k h
      by_cases hi : S i <;> by_cases hk : S k
      · exact g.injective (by simpa [hi, hk] using h)
      · exact False.elim (hk (backward hi (by simpa [hi, hk] using h)))
      · exact False.elim (hi (backward hk (by simpa [hi, hk] using h.symm)))
      · exact f.injective (by simpa [hi, hk] using h)⟩
  let g' : Matching R C :=
    ⟨fun i => if S i then f i else g i, by
      intro i k h
      by_cases hi : S i <;> by_cases hk : S k
      · exact f.injective (by simpa [hi, hk] using h)
      · exact False.elim (hk (forward hi (by simpa [hi, hk] using h)))
      · exact False.elim (hi (forward hk (by simpa [hi, hk] using h.symm)))
      · exact g.injective (by simpa [hi, hk] using h)⟩
  refine ⟨f', g', ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    change support i (if S i then g i else f i)
    by_cases hi : S i <;> simp [hi, hf i, hg i]
  · intro i
    change support i (if S i then f i else g i)
    by_cases hi : S i <;> simp [hi, hf i, hg i]
  · intro i
    by_cases hi : S i
    · rcases predecessor hi with heq | ⟨p, hp, heq⟩
      · left
        change (if S i then g i else f i) = g i₀
        simpa only [if_pos hi] using congrArg g heq
      · right
        refine ⟨p, ?_⟩
        change f p = (if S i then g i else f i)
        simpa only [if_pos hi] using heq
    · refine Or.inr ⟨i, ?_⟩
      change f i = (if S i then g i else f i)
      simp [hi]
  · refine ⟨i₀, ?_⟩
    change (if S i₀ then g i₀ else f i₀) = g i₀
    simp [hs₀]
  · unfold weight
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    change w i (if S i then g i else f i) + w i (if S i then f i else g i) = _
    by_cases hsi : S i <;> simp [hsi, add_comm]

theorem exists_sparseMaximum (support : R → C → Prop)
    (w : R → C → ℝ) (f₀ : Matching R C) (hf₀ : Supported support f₀) :
    ∃ f, Supported support f ∧ SparseMaximum support w f := by
  classical
  let F := (Finset.univ : Finset (Matching R C)).filter (Supported support)
  have hF : F.Nonempty := ⟨f₀, by simp [F, hf₀]⟩
  obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image F (weight w) hF
  refine ⟨f, (Finset.mem_filter.mp hf).2, ?_⟩
  intro g hg
  exact hmax g (by simp [F, hg])

/-- The expanded circuit / maximum-assignment equivalence includes every
rank-valid support, including nonuniform underlying matroids. -/
theorem sparse_circuit_iff_loopFree (support : R → C → Prop)
    (w : R → C → ℝ) (f₀ : Matching R C) (hf₀ : Supported support f₀) :
    SparseCircuitCondition support w ↔ SparseLoopFree support w := by
  constructor
  · intro hc j
    obtain ⟨f, hf, hmax⟩ := exists_sparseMaximum support w f₀ hf₀
    by_cases hj : Uses f j
    · exact ⟨f, hf, hj, hmax⟩
    · obtain ⟨g, hg, hwithin, huses, hge⟩ :=
        hc f hf j hj (fun h hh _ => hmax h hh)
      exact ⟨g, hg, huses, fun h hh => (hmax h hh).trans hge⟩
  · intro hl f hf j hj hlocal
    obtain ⟨g, hg, ⟨i₀, hi₀⟩, hmax⟩ := hl j
    obtain ⟨f', g', hf', hg', hwithin, huses, hsum⟩ :=
      alternating_switch_supported support w f g hf hg i₀
        (by simpa [hi₀] using hj)
    refine ⟨f', hf', ?_, ?_, ?_⟩
    · simpa [hi₀] using hwithin
    · simpa [hi₀] using huses
    · have hle := hmax g' hg'
      linarith

theorem completion_supported_weight (support : R → C → Prop)
    (A : R → C → ℝ) (y : C → ℝ) (T : ℝ)
    (f : Matching R C) (hf : Supported support f) :
    weight (shifted (completePresentation support A T) y) f =
      weight (shifted A y) f := by
  classical
  unfold weight
  apply Finset.sum_congr rfl
  intro i hi
  simp [shifted, completePresentation, hf i]

/-- Every newly introduced assignment loses strictly to any supported
assignment, uniformly over the whole bounded coordinate box. -/
theorem completion_new_assignment_loses (support : R → C → Prop)
    (A : R → C → ℝ) (y : C → ℝ) (K B : ℝ)
    (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hA : ∀ i j, |A i j| ≤ K) (hy : ∀ j, |y j| ≤ B)
    (f₀ g : Matching R C) (hf₀ : Supported support f₀)
    (hg : ¬ Supported support g) :
    weight (shifted (completePresentation support A (truncationLevel R K B)) y) g <
      weight (shifted (completePresentation support A (truncationLevel R K B)) y) f₀ := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, ¬ support i (g i) := by
    simpa [Supported] using hg
  let N : ℝ := Fintype.card R
  let T := truncationLevel R K B
  let W := shifted (completePresentation support A T) y
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hT : T ≤ K := by
    dsimp [T, truncationLevel, N]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ Fintype.card R from Nat.cast_nonneg _)
      (add_nonneg hK hB)]
  have upper_edge (i : R) :
      W i (g i) ≤ K + B + if i = i₀ then T - K else 0 := by
    have hylo := (abs_le.mp (hy (g i))).1
    by_cases hi : i = i₀
    · subst i
      have heq : W i₀ (g i₀) = T - y (g i₀) := by
        simp [W, shifted, completePresentation, hi₀]
      rw [heq, if_pos rfl]
      linarith
    · have ha : completePresentation support A T i (g i) ≤ K := by
        by_cases hs : support i (g i)
        · simpa [completePresentation, hs] using (abs_le.mp (hA i (g i))).2
        · simpa [completePresentation, hs] using hT
      simp only [hi, if_false, add_zero]
      dsimp [W, shifted]
      linarith
  have upper : weight W g ≤ N * (K + B) + (T - K) := by
    calc
      weight W g ≤ ∑ i : R, (K + B + if i = i₀ then T - K else 0) :=
        Finset.sum_le_sum (fun i _ => upper_edge i)
      _ = N * (K + B) + (T - K) := by
        simp [Finset.sum_add_distrib, N]
        ring
  have lower_edge (i : R) : -(K + B) ≤ W i (f₀ i) := by
    have ha := (abs_le.mp (hA i (f₀ i))).1
    have hyhi := (abs_le.mp (hy (f₀ i))).2
    simp only [W, shifted, completePresentation, hf₀ i, if_true]
    linarith
  have lower : -N * (K + B) ≤ weight W f₀ := by
    calc
      -N * (K + B) = ∑ _i : R, -(K + B) := by simp [N]; ring
      _ ≤ weight W f₀ := Finset.sum_le_sum (fun i _ => lower_edge i)
  change weight W g < weight W f₀
  have hlevel : T = -2 * N * (K + B) - 1 := rfl
  nlinarith

/-- Exact equality of the maximum-assignment families on a bounded box. -/
theorem completion_maximum_iff (support : R → C → Prop)
    (A : R → C → ℝ) (y : C → ℝ) (K B : ℝ)
    (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hA : ∀ i j, |A i j| ≤ K) (hy : ∀ j, |y j| ≤ B)
    (f₀ : Matching R C) (hf₀ : Supported support f₀) (f : Matching R C) :
    IsMaximum (shifted (completePresentation support A (truncationLevel R K B)) y) f ↔
      Supported support f ∧ SparseMaximum support (shifted A y) f := by
  constructor
  · intro hf
    have hs : Supported support f := by
      by_contra hnot
      have hlt := completion_new_assignment_loses support A y K B hK hB hA hy
        f₀ f hf₀ hnot
      exact (not_lt_of_ge (hf f₀)) hlt
    refine ⟨hs, ?_⟩
    intro g hg
    have hle := hf g
    simpa only [completion_supported_weight support A y _ g hg,
      completion_supported_weight support A y _ f hs] using hle
  · rintro ⟨hs, hf⟩ g
    by_cases hg : Supported support g
    · simpa only [completion_supported_weight support A y _ g hg,
        completion_supported_weight support A y _ f hs] using hf g hg
    · exact le_of_lt (completion_new_assignment_loses support A y K B hK hB hA hy
        f g hs hg)

/-- The sparse and completed tropical linear spaces agree on the entire
bounded box, not merely on a selected finite sample. -/
theorem completion_locus_iff (support : R → C → Prop)
    (A : R → C → ℝ) (y : C → ℝ) (K B : ℝ)
    (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hA : ∀ i j, |A i j| ≤ K) (hy : ∀ j, |y j| ≤ B)
    (f₀ : Matching R C) (hf₀ : Supported support f₀) :
    InStiefel (completePresentation support A (truncationLevel R K B)) y ↔
      SparseInStiefel support A y := by
  letI : Nonempty (Matching R C) := ⟨f₀⟩
  rw [InStiefel, SparseInStiefel, circuit_iff_loopFree,
    sparse_circuit_iff_loopFree support _ f₀ hf₀]
  constructor
  · intro h j
    obtain ⟨f, huses, hf⟩ := h j
    obtain ⟨hs, hmax⟩ :=
      (completion_maximum_iff support A y K B hK hB hA hy f₀ hf₀ f).mp hf
    exact ⟨f, hs, huses, hmax⟩
  · intro h j
    obtain ⟨f, hs, huses, hf⟩ := h j
    exact ⟨f, huses,
      (completion_maximum_iff support A y K B hK hB hA hy f₀ hf₀ f).mpr ⟨hs, hf⟩⟩

theorem matrixBound_nonneg (A : R → C → ℝ) : 0 ≤ matrixBound A := by
  unfold matrixBound
  positivity

theorem le_matrixBound (A : R → C → ℝ) (i : R) (j : C) :
    |A i j| ≤ matrixBound A := by
  classical
  calc
    |A i j| ≤ ∑ k : C, |A i k| :=
      Finset.single_le_sum (fun k _ => abs_nonneg (A i k)) (Finset.mem_univ j)
    _ ≤ matrixBound A := by
      unfold matrixBound
      exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => abs_nonneg (A k l)))
        (Finset.mem_univ i)

theorem pointsBound_nonneg (y : I → C → ℝ) : 0 ≤ pointsBound y :=
  matrixBound_nonneg y

theorem le_pointsBound (y : I → C → ℝ) (i : I) (j : C) :
    |y i j| ≤ pointsBound y := le_matrixBound y i j

/-- One explicitly given finite completion preserves every fitted point
simultaneously, with no approximation in its coordinates or loss. -/
theorem finite_sample_completion (support : R → C → Prop)
    (A : R → C → ℝ) (f₀ : Matching R C) (hf₀ : Supported support f₀)
    (y : I → C → ℝ) (hy : ∀ i, SparseInStiefel support A (y i)) :
    ∀ i, InStiefel
      (completePresentation support A (truncationLevel R (matrixBound A) (pointsBound y)))
      (y i) := by
  intro i
  exact (completion_locus_iff support A (y i) (matrixBound A) (pointsBound y)
    (matrixBound_nonneg A) (pointsBound_nonneg y) (le_matrixBound A)
    (le_pointsBound y i) f₀ hf₀).mpr (hy i)

theorem full_support_circuit_iff (w : R → C → ℝ) :
    SparseCircuitCondition (fun _ _ => True) w ↔ CircuitCondition w := by
  constructor
  · intro h f j hj hlocal
    obtain ⟨g, hg, hwithin, huses, hge⟩ := h f (fun _ => trivial) j hj
      (fun g _ hwithin => hlocal g hwithin)
    exact ⟨g, hwithin, huses, hge⟩
  · intro h f hf j hj hlocal
    obtain ⟨g, hwithin, huses, hge⟩ := h f j hj
      (fun g hwithin => hlocal g (fun _ => trivial) hwithin)
    exact ⟨g, (fun _ => trivial), hwithin, huses, hge⟩

/-- The finite and extended-presentation problems have exactly the same
finite fitted-point loss sublevels. No LP-duality assumption is used. -/
theorem sparse_regression_iff_finite [Nonempty C] [Nonempty (Matching R C)]
    (x : I → C → ℝ) (q : ℝ) :
    SparseDistanceRegression (R := R) x q ↔ DistanceRegression (R := R) x q := by
  constructor
  · rintro ⟨support, A, f₀, y, hf₀, hy, hq⟩
    exact ⟨completePresentation support A
        (truncationLevel R (matrixBound A) (pointsBound y)), y,
      finite_sample_completion support A f₀ hf₀ y hy, hq⟩
  · rintro ⟨A, y, hy, hq⟩
    classical
    let f₀ : Matching R C := Classical.choice inferInstance
    refine ⟨(fun _ _ => True), A, f₀, y, (fun _ => trivial), ?_, hq⟩
    intro i
    exact (full_support_circuit_iff (shifted A (y i))).mpr (hy i)

/-- The same polynomial indicator model solves the complete extended-entry
domain. The only extra hypothesis is the previously explicit Background D. -/
theorem sparse_regression_iff_indicator [Nonempty C] [Nonempty (Matching R C)]
    (hduality : ∀ w : R → C → ℝ, AssignmentDuality w)
    (x : I → C → ℝ) (q : ℝ) :
    SparseDistanceRegression (R := R) x q ↔ IndicatorRegression (R := R) x q := by
  rw [sparse_regression_iff_finite, ← regression_iff_distance,
    regression_iff_indicator hduality]

end StiefelRegression
