module

public import TripletPareto.Anchor
public import TripletPareto.Grown

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

variable {r : Nat}

theorem example_mem : ∀ t ∈ profile, t ∈ examples := by decide +kernel

theorem distinct_rows : ∀ q ∈ validTriples,
    q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2 := by decide +kernel

theorem occurrence_copy (i : Fin r) (q : Triple) (d : q ∈ validTriples) :
    occurrences (assign i q) = support q := by
  unfold occurrences growProfile support
  rw [List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun t ht => ?_
  have e : recorded (grown r t) (assign i q) ↔ Displays t q :=
    copy_display (example_mem _ ht) _ _ (distinct_rows _ d)
  simp [e]

theorem occurrence_extra (q : Request r) (d : q ∈ extra r) : occurrences q = 3 := by
  have e := fun t (h : t ∈ examples) => extra_display h r q d
  simp [occurrences,growProfile,profile,e inputA (by decide),e inputB (by decide),
    e inputC (by decide)]

theorem filtered_gain (xs : List Triple) (p u : Triple → Bool) :
    ((xs.filter p).map fun q => support q * flag u q).sum =
    gain (((xs.map fun q => (q,support q)).filter
      (fun row => decide (row.2 ≠ 0))).filter (fun row => p row.1)) u := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    unfold gain at *
    by_cases z : support q = 0 <;> cases e : p q <;>
      simp only [List.filter_cons,List.map_cons,e,decide_eq_true_eq] <;> simp [e,z] at * <;> omega

theorem block_gain (i : Fin r) (H : Family (Label r)) (p : Triple → Bool) :
    blockValue i H p =
      gain (weights.filter fun row => p row.1) (projected H (sectionAt i)) := by
  rw [← weights_correct,← filtered_gain]
  unfold blockValue
  apply congrArg List.sum
  refine List.map_congr_left fun q h => ?_
  rw [award,occurrence_copy i q (List.mem_filter.mp h).1]
  unfold flag projected
  by_cases e : Restricts H (sectionAt i) q <;> simp [e,show recorded H (assign i q) ↔ Restricts H (sectionAt i) q from Iff.rfl]

theorem bonus_gain (H : Family (Label r)) :
    ((extra r).map (award H)).sum = 3 * preserved H := by
  suffices ∀ xs : List (Request r), (∀ q ∈ xs, q ∈ extra r) →
      (xs.map (award H)).sum = 3 * (xs.filter fun q => decide (recorded H q)).length by
    exact this _ (fun _ h => h)
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro p
    have e := ih (fun q h => p _ (by simp [h]))
    rw [List.map_cons,List.sum_cons,e,award,occurrence_extra x (p _ (by simp))]
    by_cases d : recorded H x <;> simp [d] <;> omega

/-- `lem:score` The profile score decomposes into the fixed part, the anchor scores and the unanimous extra requests. -/
theorem score_formula (i : Fin r) (H : Family (Label r)) :
    actualScore i H = liftedScore i H := by
  unfold actualScore liftedScore
  rw [block_gain,bonus_gain]
  change core H i + _ + _ = _
  have e (j : Fin r) : blockValue j H anchored = anchor H j := block_gain _ _ _
  simp only [e]

theorem nonpivot_eq (i j : Fin r) (x : Taxon) (h : x ≠ 5) :
    sectionAt i x = sectionAt j x := by
  have e : x.val < 5 := (by decide +kernel : ∀ z : Taxon, z ≠ 5 → z.val < 5) x h
  simp [sectionAt,e]

theorem core_independent (H : Family (Label r)) (i j : Fin r) : core H i = core H j := by
  unfold core gain
  apply congrArg List.sum
  refine List.map_congr_left fun q h => ?_
  have a := (List.mem_filter.mp h).2
  simp [anchored] at a
  unfold flag projected Restricts
  rw [nonpivot_eq i j _ a.1.1, nonpivot_eq i j _ a.1.2, nonpivot_eq i j _ a.2]

theorem copy_gain {t : Tree} (ht : t ∈ examples) (i : Fin r) (p : Row → Bool) :
    gain (weights.filter p) (projected (grown r t) (sectionAt i)) =
      gain (weights.filter p) (mark t) := by
  have good : ∀ w ∈ weights, w.1 ∈ validTriples := by decide +kernel
  unfold gain
  apply congrArg List.sum
  refine List.map_congr_left fun q h => ?_
  have e : projected (grown r t) (sectionAt i) q.1 = mark t q.1 :=
    decide_eq_decide.mpr (copy_display ht i _ (distinct_rows _ (good _ (List.mem_filter.mp h).1)))
  simp [flag,e]

theorem copy_preserved {t : Tree} (ht : t ∈ examples) (r : Nat) :
    preserved (grown r t) = (extra r).length :=
  List.length_filter_eq_length_iff.mpr fun q h => decide_eq_true (extra_display ht r q h)

theorem preserved_all (H : Family (Label r)) (e : preserved H = (extra r).length) :
    ∀ q ∈ extra r, recorded H q :=
  fun q h => of_decide_eq_true (List.length_filter_eq_length_iff.mp e q h)

theorem score_independent (H : Family (Label r)) (i j : Fin r) :
    actualScore i H = actualScore j H := by
  rw [score_formula,score_formula,liftedScore,liftedScore,core_independent H i j]

/-- `lem:profile` Each input is binary and displays the common resolution to the exclusion of its rival. -/
theorem input_properties (i : Fin r) : ∀ H ∈ growProfile r,
    Binary H ∧ keeps H ∧ ¬opposes H := by
  intro H h
  obtain ⟨t,m,rfl⟩ := List.mem_map.mp h
  have e := example_mem _ m
  have k : keeps (grown r t) := (copy_display e i (0,1,2) (by decide)).mpr (unanimous_triplet _ m)
  have b := grown_binary e r
  exact ⟨b,k,incompatible b.1 k⟩

theorem separate_grown {s t : Tree} (ds : s ∈ examples) (dt : t ∈ examples)
    (i : Fin r) (q : Triple) (u : q ∈ validTriples)
    (a : Displays s q) (b : ¬ Displays t q) : grown r s ≠ grown r t := by
  intro h
  have d := (copy_display ds i _ (distinct_rows _ u)).mpr a
  rw [h, copy_display dt i _ (distinct_rows _ u)] at d
  exact b d

/-- `lem:distinct` The input hierarchies are distinct. -/
theorem profile_distinct (i : Fin r) : (growProfile r).Nodup := by
  have ab : grown r inputA ≠ grown r inputB :=
    separate_grown (by decide) (by decide) i (0,4,1) (by decide) (by decide) (by decide)
  have ac : grown r inputA ≠ grown r inputC :=
    separate_grown (by decide) (by decide) i (0,4,1) (by decide) (by decide) (by decide)
  have bc : grown r inputB ≠ grown r inputC :=
    separate_grown (by decide) (by decide) i (0,1,3) (by decide) (by decide) (by decide)
  simp [growProfile,profile,ab,ac,bc]

end
end TripletPareto
