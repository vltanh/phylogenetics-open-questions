import TransversionCount.Automaton

noncomputable section
open scoped BigOperators

namespace TransversionCount.Tree

theorem conditional_iff_root_distributions (q : Vec) :
    (∀ i, q i = 0) ↔ ∀ p : Vec, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      (∑ i, p i * q i) = 0 := by
  constructor
  · intro h p hp hs
    simp only [h, mul_zero, Finset.sum_const_zero]
  · intro h i
    have hp : ∀ j, 0 ≤ unit i j := by intro j; rw [unit_coordinate]; split <;> norm_num
    have hs : (∑ j, unit i j) = 1 := by simp [unit_coordinate]
    simpa [unit_coordinate, ite_mul] using h (unit i) hp hs

theorem observation_inverse (t : Tree) (w z : t.Word) :
    (∑ x, t.observation w x * t.inverseObservation x z) =
      if w = z then 1 else 0 := by
  induction t with
  | leaf =>
      change (∑ x : Fin 4, toStates (unit (show Letter from w)) x *
        fromStates (unit x) (show Letter from z)) =
        if (show Letter from w) = (show Letter from z) then 1 else 0
      rw [Fin.sum_univ_four]
      fin_cases w <;> fin_cases z <;>
        norm_num [toStates, fromStates, unit, Pi.single_apply]
  | fork l r il ir =>
      change (∑ x : l.Word × r.Word, (l.observation w.1 x.1 * r.observation w.2 x.2) *
        (l.inverseObservation x.1 z.1 * r.inverseObservation x.2 z.2)) =
        if (w : l.Word × r.Word) = z then 1 else 0
      rw [Fintype.sum_prod_type]
      calc
        (∑ a, ∑ b, (l.observation w.1 a * r.observation w.2 b) *
            (l.inverseObservation a z.1 * r.inverseObservation b z.2)) =
            (∑ a, l.observation w.1 a * l.inverseObservation a z.1) *
              (∑ b, r.observation w.2 b * r.inverseObservation b z.2) := by
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          ring
        _ = if w = z then 1 else 0 := by
          rw [il, ir]
          have hp : w = z ↔ w.1 = z.1 ∧ w.2 = z.2 := Prod.ext_iff
          by_cases hl : w.1 = z.1 <;> by_cases hr : w.2 = z.2 <;>
            simp [hp, hl, hr]

theorem inverse_observation (t : Tree) (x y : t.Word) :
    (∑ w, t.inverseObservation x w * t.observation w y) =
      if x = y then 1 else 0 := by
  induction t with
  | leaf =>
      change (∑ w : Fin 4, fromStates (unit (show Letter from x)) w *
        toStates (unit w) (show Letter from y)) =
        if (show Letter from x) = (show Letter from y) then 1 else 0
      rw [Fin.sum_univ_four]
      fin_cases x <;> fin_cases y <;>
        norm_num [toStates, fromStates, unit, Pi.single_apply]
  | fork l r il ir =>
      change (∑ w : l.Word × r.Word, (l.inverseObservation x.1 w.1 * r.inverseObservation x.2 w.2) *
        (l.observation w.1 y.1 * r.observation w.2 y.2)) =
        if (x : l.Word × r.Word) = y then 1 else 0
      rw [Fintype.sum_prod_type]
      calc
        (∑ a, ∑ b, (l.inverseObservation x.1 a * r.inverseObservation x.2 b) *
            (l.observation a y.1 * r.observation b y.2)) =
            (∑ a, l.inverseObservation x.1 a * l.observation a y.1) *
              (∑ b, r.inverseObservation x.2 b * r.observation b y.2) := by
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          ring
        _ = if x = y then 1 else 0 := by
          rw [il, ir]
          have hp : x = y ↔ x.1 = y.1 ∧ x.2 = y.2 := Prod.ext_iff
          by_cases hl : x.1 = y.1 <;> by_cases hr : x.2 = y.2 <;>
            simp [hp, hl, hr]

theorem inverseObservableMap_observableMap (t : Tree) (v : t.Word → ℝ) :
    t.inverseObservableMap (t.observableMap v) = v := by
  ext w
  change (∑ x, (∑ z, v z * t.observation z x) * t.inverseObservation x w) = v w
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, observation_inverse]
  simp

theorem observableMap_inverseObservableMap (t : Tree) (f : t.Word → ℝ) :
    t.observableMap (t.inverseObservableMap f) = f := by
  ext x
  change (∑ w, (∑ y, f y * t.inverseObservation y w) * t.observation w x) = f x
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, inverse_observation]
  simp

/-- The observable tensor products are a full basis of nucleotide-pattern functions. -/
def observableEquiv (t : Tree) : (t.Word → ℝ) ≃ₗ[ℝ] (t.Word → ℝ) where
  toFun := t.observableMap
  invFun := t.inverseObservableMap
  left_inv := inverseObservableMap_observableMap t
  right_inv := observableMap_inverseObservableMap t
  map_add' := t.observableMap.map_add
  map_smul' := t.observableMap.map_smul

theorem moment_as_patterns (t : Tree) (d : t.Decor Params) (w : t.Word)
    (i : Letter) : toStates (t.run operator d w) i =
      ∑ x, t.observation w x * t.patternRun d x i := by
  induction t generalizing i with
  | leaf =>
      change toStates (operator (show Params from d) (unit (show Letter from w))) i =
        ∑ x : Letter, toStates (unit (show Letter from w)) x * sourceMatrix (show Params from d) i x
      exact (sourceMatrix_action (show Params from d) (unit w) i).symm.trans
        (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  | fork l r il ir =>
      change toStates (operator d.1 (multiply (l.run operator d.2.1 w.1) (r.run operator d.2.2 w.2))) i =
        ∑ x : l.Word × r.Word, (l.observation w.1 x.1 * r.observation w.2 x.2) *
          (∑ j : Letter, sourceMatrix d.1 i j * (l.patternRun d.2.1 x.1 j * r.patternRun d.2.2 x.2 j))
      rw [← sourceMatrix_action, Fintype.sum_prod_type]
      simp_rw [toStates_product, il, ir]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem unstem_moment_as_patterns (t : Tree) (d : t.Decor Params)
    (w : t.Word) (i : Letter) : toStates (t.runUnstem operator d w) i =
      ∑ x, t.observation w x * t.patternUnstem d x i := by
  cases t with
  | leaf =>
      change toStates (unit (show Letter from w)) i =
        ∑ x : Letter, toStates (unit (show Letter from w)) x * unit x i
      simp [unit_coordinate, mul_ite]
  | fork l r =>
      change toStates (multiply (l.run operator d.2.1 w.1) (r.run operator d.2.2 w.2)) i =
        ∑ x : l.Word × r.Word, (l.observation w.1 x.1 * r.observation w.2 x.2) *
          (l.patternRun d.2.1 x.1 i * r.patternRun d.2.2 x.2 i)
      rw [toStates_product, moment_as_patterns, moment_as_patterns, Fintype.sum_prod_type, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring

/-- Exact conversion of arbitrary homogeneous linear relations. -/
theorem pattern_relation (t : Tree) (v : t.Word → ℝ)
    (d : t.Decor Params) (i : Letter) :
    (∑ x, t.observableMap v x * t.patternUnstem d x i) =
      ∑ w, v w * toStates (t.runUnstem operator d w) i := by
  change (∑ x, (∑ w, v w * t.observation w x) * t.patternUnstem d x i) = _
  simp_rw [unstem_moment_as_patterns, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro x hx
  ring

theorem mem_patternInvariantSpace_iff (t : Tree) (v : t.Word → ℝ) :
    t.observableMap v ∈ t.PatternInvariantSpace ↔ v ∈ t.InvariantSpace := by
  rw [mem_invariantSpace_iff_ordinary, ordinary_iff_nucleotide_relations]
  change (∀ d, t.allLabels Strict d → ∀ i,
    (∑ x, t.observableMap v x * t.patternUnstem d x i) = 0) ↔ _
  simp only [pattern_relation]

def patternInvariantEquiv (t : Tree) : t.InvariantSpace ≃ₗ[ℝ] t.PatternInvariantSpace where
  toFun v := ⟨t.observableMap v.1, (mem_patternInvariantSpace_iff t v.1).mpr v.2⟩
  invFun f := ⟨t.inverseObservableMap f.1, by
    apply (mem_patternInvariantSpace_iff t _).mp
    simpa only [observableMap_inverseObservableMap] using f.2⟩
  left_inv v := by apply Subtype.ext; exact inverseObservableMap_observableMap t v.1
  right_inv f := by apply Subtype.ext; exact observableMap_inverseObservableMap t f.1
  map_add' v w := by apply Subtype.ext; exact t.observableMap.map_add v.1 w.1
  map_smul' c v := by apply Subtype.ext; exact t.observableMap.map_smul c v.1

theorem pattern_dimension (t : Tree) :
    Module.finrank ℝ t.PatternInvariantSpace = Module.finrank ℝ t.InvariantSpace :=
  (patternInvariantEquiv t).finrank_eq.symm

end TransversionCount.Tree
