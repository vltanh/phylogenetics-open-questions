module
public import Centrality.Defs
@[expose] public section

namespace Centrality

/-- The addresses list every vertex once and include the degree-two root. -/
theorem vertex_enumeration (t : Tree) : (vertices t).Nodup ∧ (vertices t).length + 1 = 2 * tips t := by
  induction t with
  | leaf => simp [vertices, tips]
  | fork l r hl hr =>
    constructor
    · have nl := hl.1.map (show Function.Injective (false :: · : V → V) from fun _ _ h => (List.cons.inj h).2)
      have nr := hr.1.map (show Function.Injective (true :: · : V → V) from fun _ _ h => (List.cons.inj h).2)
      have disjoint : List.Disjoint ((vertices l).map (false :: ·)) ((vertices r).map (true :: ·)) := by
        intro x xl xr
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp xl
        obtain ⟨b, _, eq⟩ := List.mem_map.mp xr
        cases (List.cons.inj eq).1
      apply List.nodup_cons.mpr
      exact ⟨by simp, nl.append nr disjoint⟩
    · simp only [vertices, tips, List.length_cons, List.length_append, List.length_map]
      have hl := hl.2
      have hr := hr.2
      omega

instance (a : Agg) (b : Bool) : Decidable (violatesCloseness a b) := by
  unfold violatesCloseness
  split <;> infer_instance

/-- Exact finite obstructions for each closeness aggregate in both directions. -/
theorem exact_closeness_witnesses (a : Agg) (imbalance : Bool) : violatesCloseness a imbalance := by
  cases a <;> cases imbalance <;> decide +kernel

private theorem fails_of_witness (a : Agg) (imbalance : Bool) (hw : violatesCloseness a imbalance) :
    ¬ Balance (if imbalance then fun t => -close a t else close a) := by
  intro axiomProof
  unfold violatesCloseness at hw
  dsimp only at hw
  split at hw
  · rename_i special
    obtain ⟨rfl, rfl⟩ := special
    obtain ⟨tipsEq, different, tie⟩ := hw
    have balanced := axiomProof.2 3 W (by exact tipsEq)
    exact different (balanced.2.mp tie)
  · rename_i usual
    obtain ⟨noncomb, wrongDirection⟩ := hw
    cases imbalance with
    | false =>
      have caterpillar := axiomProof.1 (closenessWitness a false)
      simp only [Bool.false_eq_true, ite_false] at caterpillar wrongDirection
      have h := caterpillar.2.mp (le_antisymm caterpillar.1 wrongDirection)
      simp [noncomb] at h
    | true =>
      have caterpillar := axiomProof.1 (closenessWitness a true)
      simp only [ite_true, neg_le_neg_iff, neg_inj] at caterpillar wrongDirection
      have h := caterpillar.2.mp (le_antisymm wrongDirection caterpillar.1)
      simp [noncomb] at h

/-- None of the source aggregates of unit-edge closeness satisfies either axiom. -/
theorem closenessFails (a : Agg) : ¬ Balance (close a) ∧ ¬ Imbalance (close a) := by
  exact ⟨fails_of_witness a false (exact_closeness_witnesses a false),
    fails_of_witness a true (exact_closeness_witnesses a true)⟩

/-- Both equalities use the all-vertex minimum or median on the indicated tree shape. -/
theorem exactClosenessTies :
    close .min W = (1 / 57 : ℚ) ∧ close .min (perfect 3) = (1 / 57 : ℚ) ∧
      close .median (D 2) = (1 / 30 : ℚ) ∧ close .median (comb 6) = (1 / 30 : ℚ) := by
  decide +kernel

private theorem insert_eq {R : Type} [LinearOrder R] (x : R) (xs : List R) :
    insertOrdered x xs = List.orderedInsert (· ≤ ·) x xs := by
  induction xs with
  | nil => rw [insertOrdered, List.orderedInsert_nil]
  | cons y ys ih => rw [insertOrdered, List.orderedInsert_cons, ih]

private theorem ordered_eq {R : Type} [LinearOrder R] (xs : List R) :
    orderedValues xs = xs.insertionSort (· ≤ ·) := by
  induction xs with
  | nil => rw [orderedValues, List.insertionSort_nil]
  | cons x xs ih => rw [orderedValues, List.insertionSort_cons, ih, insert_eq]

private theorem average_cast (xs : List ℚ) : ((average xs : ℚ) : ℝ) = average (xs.map (↑)) := by
  simp only [average, Rat.cast_div, Rat.cast_list_sum, List.length_map, Rat.cast_natCast]

private theorem optional_cast (x : Option ℚ) : (x.getD 0 : ℝ) = (x.map (↑)).getD 0 := by
  cases x <;> simp

private theorem aggregate_cast (a : Agg) (xs : List ℚ) :
    ((aggregate a xs : ℚ) : ℝ) = aggregate a (xs.map (↑)) := by
  have sort_cast : (orderedValues xs).map ((↑) : ℚ → ℝ) =
      orderedValues (xs.map ((↑) : ℚ → ℝ)) := by
    rw [ordered_eq, ordered_eq]
    exact List.map_insertionSort (· ≤ ·) (· ≤ ·) _ xs (by intro a _ b _; exact Rat.cast_le.symm)
  cases a with
  | max =>
    change (((orderedValues xs).getLast?.getD 0 : ℚ) : ℝ) =
      (orderedValues (xs.map (↑))).getLast?.getD 0
    rw [← sort_cast, List.getLast?_map]
    exact optional_cast _
  | min =>
    change (((orderedValues xs).head?.getD 0 : ℚ) : ℝ) =
      (orderedValues (xs.map (↑))).head?.getD 0
    rw [← sort_cast, List.head?_map]
    exact optional_cast _
  | mean => exact average_cast xs
  | median =>
    change ((((orderedValues xs)[xs.length / 2]?).getD 0 : ℚ) : ℝ) =
      ((orderedValues (xs.map (↑)))[(xs.map ((↑) : ℚ → ℝ)).length / 2]?).getD 0
    rw [← sort_cast, List.length_map, List.getElem?_map]
    exact optional_cast _
  | variance =>
    change ((average (xs.map fun x => (x - average xs) ^ 2) : ℚ) : ℝ) =
      average ((xs.map ((↑) : ℚ → ℝ)).map fun x => (x - average (xs.map (↑))) ^ 2)
    rw [average_cast]
    congr 1
    simp only [List.map_map, Function.comp_def, Rat.cast_pow, Rat.cast_sub, average_cast]

private theorem closeness_cast (t : Tree) (weight : V → ℚ) (v : V) :
    ((weightedCloseness t weight v : ℚ) : ℝ) = weightedCloseness t (fun u => (weight u : ℝ)) v := by
  simp only [weightedCloseness, Rat.cast_inv, Rat.cast_list_sum, List.map_map, Function.comp_def]

private theorem weighted_aggregate_cast (a : Agg) (weight : V → ℚ) (t : Tree) :
    ((weightedAggregate a weight t : ℚ) : ℝ) = weightedAggregate a (fun u => (weight u : ℝ)) t := by
  rw [weightedAggregate, weightedAggregate, aggregate_cast, List.map_map]
  congr 1
  exact List.map_congr_left (fun v _ => closeness_cast t weight v)

private theorem balance_of_cast {f : Tree → ℚ} (h : Balance (fun t => (f t : ℝ))) : Balance f := by
  simpa [Balance] using h

/-- The exact unit-edge witnesses also refute the real-valued closeness indices. -/
theorem realClosenessFails (a : Agg) :
    ¬ Balance (weightedAggregate a (fun _ => (1 : ℝ))) ∧
      ¬ Imbalance (weightedAggregate a (fun _ => (1 : ℝ))) := by
  have eq : (weightedAggregate a (fun _ => (1 : ℝ))) = (fun t => (close a t : ℝ)) := by
    funext t
    simpa using (weighted_aggregate_cast a (fun _ => 1) t).symm
  rw [eq]
  refine ⟨fun h => (closenessFails a).1 (balance_of_cast h), ?_⟩
  intro h
  apply (closenessFails a).2
  exact balance_of_cast (f := fun t => -close a t) (by simpa [Imbalance] using h)

/-- Positive real branch weighting does not universally satisfy either balance axiom. -/
theorem positiveWeightedClosenessFails (a : Agg) :
    ¬ (∀ w : V → ℝ, (∀ v, 0 < w v) → Balance (weightedAggregate a w)) ∧
      ¬ (∀ w : V → ℝ, (∀ v, 0 < w v) → Imbalance (weightedAggregate a w)) := by
  exact ⟨fun h => (realClosenessFails a).1 (h (fun _ => 1) (fun _ => zero_lt_one)),
    fun h => (realClosenessFails a).2 (h (fun _ => 1) (fun _ => zero_lt_one))⟩

/-- Setting the least Perron entry to one makes the minimum aggregate constant. -/
theorem minimumOneFails (coordinates : Tree → V → ℝ)
    (normalized : ∀ t, aggregate .min ((vertices t).map (coordinates t)) = 1) :
    ¬ Balance (fun t => aggregate .min ((vertices t).map (coordinates t))) ∧
      ¬ Imbalance (fun t => aggregate .min ((vertices t).map (coordinates t))) := by
  have obstruction : isComb (D 0) ≠ true := by decide
  constructor
  · intro h
    exact obstruction ((h.1 (D 0)).2.mp (by simp [normalized]))
  · intro h
    exact obstruction ((h.1 (D 0)).2.mp (by simp [normalized]))

end Centrality
