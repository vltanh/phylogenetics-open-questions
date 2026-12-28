module
public import AlloppPrior.Counts

@[expose] public section

namespace AlloppPrior
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

private theorem sum_range_list (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem sum_flatMap_map {A B : Type*} (xs : List A) (g : A → List B) (f : B → ℝ) :
    ((xs.flatMap g).map f).sum = (xs.map fun x => ((g x).map f).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem sum_mul_map {A : Type*} (xs : List A) (f : A → ℝ) (c : ℝ) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

theorem branch_sum (n : ℕ) (tag : ℕ → Event) (ps : List (List Event))
    (f : List Event → ℝ) :
    (((List.range n).flatMap fun i => ps.map fun es => tag i :: es).map f).sum =
      ∑ i ∈ Finset.range n, (ps.map fun es => f (tag i :: es)).sum := by
  rw [sum_flatMap_map]
  simp only [List.map_map, Function.comp_def]
  exact sum_range_list _ _

/-- The recurrence sums concrete complete indexed histories, not a postulated count law. -/
theorem history_sum_eq_stepPGF (a theta z : ℝ) (fuel d t : ℕ) :
    ((histories fuel d t).map (pathFactor a theta z d t)).sum = stepPGF a theta z fuel d t := by
  induction fuel generalizing d t with
  | zero =>
      by_cases hs : d = 1 ∧ t = 0 <;> simp [histories, stepPGF, hs, pathFactor]
  | succ fuel ih =>
      by_cases hs : d = 1 ∧ t = 0
      · simp [histories, stepPGF, hs, pathFactor]
      · simp only [histories, stepPGF, ite_eq_right hs, List.map_append, List.sum_append]
        rw [branch_sum, branch_sum, branch_sum]
        simp only [pathFactor, eventRate, nextD, nextT, mul_one, sum_mul_map, ih]

private theorem countWeight_dip (a theta : ℝ) (d t h i : ℕ) (es : List Event) :
    pathCountWeight a theta d t h (.diploid i :: es) =
      a / totalRate a theta d t * pathCountWeight a theta (d - 1) t h es := by
  simp only [pathCountWeight, hybridCount, List.filter_cons, Bool.false_eq_true,
    ite_false, pathFactor, eventRate, nextD, nextT, mul_one]
  split_ifs <;> simp_all

private theorem countWeight_tetra (a theta : ℝ) (d t h i : ℕ) (es : List Event) :
    pathCountWeight a theta d t h (.tetraploid i :: es) =
      2 / totalRate a theta d t * pathCountWeight a theta d (t - 1) h es := by
  simp only [pathCountWeight, hybridCount, List.filter_cons, Bool.false_eq_true,
    ite_false, pathFactor, eventRate, nextD, nextT, mul_one]
  split_ifs <;> simp_all

private theorem countWeight_hybrid_zero (a theta : ℝ) (d t i : ℕ) (es : List Event) :
    pathCountWeight a theta d t 0 (.hybrid i :: es) = 0 := by
  simp [pathCountWeight, hybridCount]

private theorem countWeight_hybrid_succ (a theta : ℝ) (d t h i : ℕ) (es : List Event) :
    pathCountWeight a theta d t (h + 1) (.hybrid i :: es) =
      theta / totalRate a theta d t * pathCountWeight a theta (d + 2) (t - 1) h es := by
  simp only [pathCountWeight, hybridCount, List.filter_cons, ite_true, List.length_cons,
    Nat.add_right_cancel_iff, pathFactor, eventRate, nextD, nextT, mul_one]
  split_ifs <;> simp_all

/-- Count-specific masses sum the concrete history probabilities in each count fibre. -/
theorem history_sum_eq_stepMass (a theta : ℝ) (fuel d t h : ℕ) :
    ((histories fuel d t).map (pathCountWeight a theta d t h)).sum =
      stepMass a theta fuel d t h := by
  induction fuel generalizing d t h with
  | zero =>
      by_cases hs : d = 1 ∧ t = 0
      · rcases hs with ⟨rfl, rfl⟩
        cases h <;> simp [histories, stepMass, pathCountWeight, pathFactor, hybridCount]
      · simp [histories, stepMass, hs, show ¬ (d = 1 ∧ t = 0 ∧ h = 0) from fun h => hs ⟨h.1, h.2.1⟩]
  | succ fuel ih =>
      by_cases hs : d = 1 ∧ t = 0
      · rcases hs with ⟨rfl, rfl⟩
        cases h <;> simp [histories, stepMass, pathCountWeight, pathFactor, hybridCount]
      · simp only [histories, stepMass, ite_eq_right hs, List.map_append, List.sum_append]
        rw [branch_sum, branch_sum, branch_sum]
        cases h with
        | zero =>
            simp [countWeight_dip, countWeight_tetra, countWeight_hybrid_zero,
              sum_mul_map, ih]
        | succ h =>
            simp only [countWeight_dip, countWeight_tetra, countWeight_hybrid_succ,
              Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, sum_mul_map, ih]

theorem legal_nonterminal {d t : ℕ} {e : Event} (he : legal d t e) :
    ¬ (d = 1 ∧ t = 0) := by
  rintro ⟨rfl, rfl⟩
  cases e <;> simp [legal] at he

private theorem legal_nextD_positive {d t : ℕ} {e : Event}
    (hd : 1 ≤ d) (he : legal d t e) : 1 ≤ nextD d e := by
  cases e with
  | diploid i =>
      have h2 : 2 ≤ d := by
        by_contra h
        have hz : d.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [legal, hz] at he
      simp [nextD]
      omega
  | tetraploid i => simpa [nextD] using hd
  | hybrid i => simp [nextD]

private theorem branches_nodup (n : ℕ) (tag : ℕ → Event)
    (htag : Function.Injective tag) (ps : List (List Event)) (hp : ps.Nodup) :
    ((List.range n).flatMap fun i => ps.map fun es => tag i :: es).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_, ?_⟩
  · intro i hi
    exact hp.map (fun _ _ h => (List.cons.inj h).2)
  · exact (List.nodup_range : (List.range n).Nodup).imp fun {i j} hij es hi hj => by
      rcases List.mem_map.mp hi with ⟨x, hx, hxe⟩
      rcases List.mem_map.mp hj with ⟨y, hy, hye⟩
      exact hij (htag (List.cons.inj (hxe.trans hye.symm)).1)

private theorem branches_disjoint (n m : ℕ) (tag tag' : ℕ → Event)
    (hdiff : ∀ i j, tag i ≠ tag' j) (ps qs : List (List Event)) :
    List.Disjoint ((List.range n).flatMap fun i => ps.map fun es => tag i :: es)
      ((List.range m).flatMap fun i => qs.map fun es => tag' i :: es) := by
  intro es he hf
  simp only [List.mem_flatMap, List.mem_map] at he hf
  rcases he with ⟨i, hi, x, hx, hxe⟩
  rcases hf with ⟨j, hj, y, hy, hye⟩
  exact hdiff i j (List.cons.inj (hxe.trans hye.symm)).1

/-- Histories are enumerated without multiplicities. -/
theorem histories_nodup (fuel d t : ℕ) : (histories fuel d t).Nodup := by
  induction fuel generalizing d t with
  | zero =>
      by_cases hs : d = 1 ∧ t = 0 <;> simp [histories, hs]
  | succ fuel ih =>
      by_cases hs : d = 1 ∧ t = 0
      · simp [histories, hs]
      · simp only [histories, ite_eq_right hs]
        have hd := branches_nodup (d.choose 2) Event.diploid
          (by intro i j h; cases h; rfl) _ (ih (d - 1) t)
        have ht := branches_nodup (t.choose 2) Event.tetraploid
          (by intro i j h; cases h; rfl) _ (ih d (t - 1))
        have hh := branches_nodup t Event.hybrid
          (by intro i j h; cases h; rfl) _ (ih (d + 2) (t - 1))
        refine List.Nodup.append (List.Nodup.append hd ht ?_) hh ?_
        · exact branches_disjoint _ _ Event.diploid Event.tetraploid (by intro i j h; cases h) _ _
        · intro es he hf
          rcases List.mem_append.mp he with he | he
          · exact branches_disjoint _ _ Event.diploid Event.hybrid
              (by intro i j h; cases h) _ _ he hf
          · exact branches_disjoint _ _ Event.tetraploid Event.hybrid
              (by intro i j h; cases h) _ _ he hf

/-- Every enumerated object is a genuine terminating legal event history. -/
theorem enumerated_valid (fuel d t : ℕ) (hd : 1 ≤ d) (es : List Event)
    (he : es ∈ histories fuel d t) : ValidHistory d t es := by
  induction fuel generalizing d t es with
  | zero =>
      by_cases hs : d = 1 ∧ t = 0
      · rcases hs with ⟨rfl, rfl⟩
        have hes : es = [] := by simpa [histories] using he
        subst es
        exact .stop
      · simp [histories, hs] at he
  | succ fuel ih =>
      by_cases hs : d = 1 ∧ t = 0
      · rcases hs with ⟨rfl, rfl⟩
        have hes : es = [] := by simpa [histories] using he
        subst es
        exact .stop
      · simp only [histories, ite_eq_right hs, List.mem_append, List.mem_flatMap,
          List.mem_map, List.mem_range] at he
        rcases he with (⟨i, hi, tail, htail, rfl⟩ | ⟨i, hi, tail, htail, rfl⟩) |
          ⟨i, hi, tail, htail, rfl⟩
        · exact .step hd hi (ih (d - 1) t
            (legal_nextD_positive (t := t) hd (e := .diploid i) hi) tail htail)
        · exact .step hd hi (ih d (t - 1) hd tail htail)
        · exact .step hd hi (ih (d + 2) (t - 1) (by omega) tail htail)

/-- Every legal complete history appears once its finite length fits in the budget. -/
theorem valid_enumerated {d t : ℕ} {es : List Event} (he : ValidHistory d t es)
    (fuel : ℕ) (hlen : es.length ≤ fuel) : es ∈ histories fuel d t := by
  induction he generalizing fuel with
  | stop => cases fuel <;> simp [histories]
  | @step d t e es hd hlegal htail ih =>
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          have hs := legal_nonterminal hlegal
          have hp := ih fuel (by simpa using Nat.le_of_succ_le_succ hlen)
          cases e with
          | diploid i =>
              simp only [histories, ite_eq_right hs, List.mem_append, List.mem_flatMap,
                List.mem_map, List.mem_range]
              exact Or.inl (Or.inl ⟨i, hlegal, es, hp, rfl⟩)
          | tetraploid i =>
              simp only [histories, ite_eq_right hs, List.mem_append, List.mem_flatMap,
                List.mem_map, List.mem_range]
              exact Or.inl (Or.inr ⟨i, hlegal, es, hp, rfl⟩)
          | hybrid i =>
              simp only [histories, ite_eq_right hs, List.mem_append, List.mem_flatMap,
                List.mem_map, List.mem_range]
              exact Or.inr ⟨i, hlegal, es, hp, rfl⟩

/-- All concrete history clocks have positive finite rates. -/
theorem history_clocks_positive {d t : ℕ} {es : List Event} (he : ValidHistory d t es)
    {scale a theta : ℝ} (hs : 0 < scale) (ha : 0 < a) (htheta : 0 < theta) :
    ∀ q ∈ pathClocks scale a theta d t es, 0 < q := by
  induction he with
  | stop => simp [pathClocks]
  | @step d t e es hd hlegal htail ih =>
      intro q hq
      simp only [pathClocks, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact mul_pos hs (totalRate_pos ha htheta hd (legal_nonterminal hlegal))
      · exact ih q hq

/-- Positive rate choices give every legal indexed history positive prior density. -/
theorem history_weight_positive {d t : ℕ} {es : List Event} (he : ValidHistory d t es)
    {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta) :
    0 < pathFactor a theta 1 d t es := by
  induction he with
  | stop => simp [pathFactor]
  | @step d t e es hd hlegal htail ih =>
      have hq := totalRate_pos ha htheta hd (legal_nonterminal hlegal)
      have hc : 0 < eventRate a theta e := by cases e <;> simp [eventRate, ha, htheta]
      cases e <;> simp only [pathFactor, eventRate, nextD, nextT, mul_one] at *
      all_goals positivity

/-- Full sum of integrated continuous densities across the changing history dimensions. -/
theorem continuous_history_normalized {scale a theta : ℝ}
    (hs : 0 < scale) (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    ((histories fuel d t).map fun es => pathFactor a theta 1 d t es *
      (clockIntegral (pathClocks scale a theta d t es)).toReal).sum = 1 := by
  have heq : ((histories fuel d t).map fun es => pathFactor a theta 1 d t es *
      (clockIntegral (pathClocks scale a theta d t es)).toReal) =
      (histories fuel d t).map (pathFactor a theta 1 d t) := by
    apply List.map_congr_left
    intro es hes
    have hv := enumerated_valid fuel d t hd es hes
    rw [clock_normalized _ (history_clocks_positive hv hs ha htheta)]
    simp
  rw [heq, history_sum_eq_stepPGF]
  exact history_normalized ha htheta fuel d t hd hf


/-- Integrated continuous mass in one concrete origin-count fibre. -/
theorem continuous_count_mass {scale a theta : ℝ}
    (hs : 0 < scale) (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t h : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    ((histories fuel d t).map fun es => pathCountWeight a theta d t h es *
      (clockIntegral (pathClocks scale a theta d t es)).toReal).sum =
      countMass theta t h := by
  have heq : ((histories fuel d t).map fun es => pathCountWeight a theta d t h es *
      (clockIntegral (pathClocks scale a theta d t es)).toReal) =
      (histories fuel d t).map (pathCountWeight a theta d t h) := by
    apply List.map_congr_left
    intro es hes
    have hv := enumerated_valid fuel d t hd es hes
    rw [clock_normalized _ (history_clocks_positive hv hs ha htheta)]
    simp
  rw [heq, history_sum_eq_stepMass]
  exact all_histories_count ha htheta fuel d t h hd hf

/-- The count recalibration is executable on the actual finite history enumeration. -/
theorem retarget_history_class {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t h : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1)
    (target : ℝ) (hp : countMass theta t h ≠ 0) :
    ((histories fuel d t).map fun es =>
      (target / countMass theta t h) * pathCountWeight a theta d t h es).sum = target := by
  rw [sum_mul_map, history_sum_eq_stepMass, all_histories_count ha htheta fuel d t h hd hf]
  field_simp

end AlloppPrior
