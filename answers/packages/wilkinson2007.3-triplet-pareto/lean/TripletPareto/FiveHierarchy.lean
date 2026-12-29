module

public import TripletPareto.FiveFacts
public import TripletPareto.Minimal

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

variable {H : Family (Fin 5)} {s t : Tree}

theorem crop_shows (t : Tree) (x y z : Fin 5) :
    Shows (fiveTree t) x y z ↔
      ∃ M ∈ cladeList t, Separates M (original x,original y,original z) := by
  constructor
  · rintro ⟨C,⟨M,m,rfl⟩,a,b,c⟩
    exact ⟨_,m,a,b,Bool.eq_false_iff.mpr c⟩
  rintro ⟨M,m,a,b,c⟩
  exact ⟨_,⟨M,m,rfl⟩,a,b,Bool.eq_false_iff.mp c⟩

theorem crop_restrict (ht : t ∈ fiveExamples) (q : Triple) (d : q ∈ withoutFive) :
    Restricts (fiveTree t) wrap q ↔ Displays t q := by
  obtain ⟨_,_,_,a,b,c⟩ := five_labels _ d
  rw [Restricts,crop_shows,a,b,c,five_matches _ ht q d]

theorem five_binary (ht : t ∈ fiveExamples) : Binary (fiveTree t) := by
  constructor
  · rintro _ _ ⟨A,a,rfl⟩ ⟨B,b,rfl⟩ x u v
    rcases five_mask_order _ ht _ a _ b _ u v with h|h
    · exact .inl fun y => h (original y)
    exact .inr fun y => h (original y)
  intro x y z a b c
  simp only [crop_shows]
  exact five_decides _ ht _ _ _ a b c

theorem in_examples (h : t ∈ fiveInputs) : t ∈ fiveExamples := List.mem_cons_of_mem _ h

theorem five_witness : fiveV ∈ fiveExamples := by decide

theorem five_refinement (h : Laminar H) :
    ∃ t, completeTree 31 t ∧ ∀ q ∈ withoutFive, Restricts H wrap q → Displays t q := by
  obtain ⟨t,⟨v,k⟩,d⟩ := refine_list (a := wrap) h fiveLeaves (by decide)
  refine ⟨t,⟨v,five_traces _ k⟩,?_⟩
  intro q m
  obtain ⟨x,y,z,_⟩ := five_labels q m
  exact d _ x _ y _ z

theorem trim_overlap (m : s ∈ fiveInputs) (t : Tree) :
    overlap s t =
    (withoutFive.map fun q => if Displays s q ∧ Displays t q then 1 else 0).sum := by
  suffices ∀ qs : List Triple, (∀ q ∈ qs, q ∈ validTriples) →
      (qs.map fun q => if Displays s q ∧ Displays t q then 1 else 0).sum =
      ((qs.filter oldOnly).map fun q => if Displays s q ∧ Displays t q then 1 else 0).sum from
    this validTriples (fun _ e => e)
  intro qs
  induction qs with
  | nil => simp
  | cons q qs ih =>
    intro good
    have e := ih (fun x g => good x (by simp [g]))
    cases k : oldOnly q with
    | true => simp [k,e]
    | false =>
      have u : ¬ Displays s q := fun h => Bool.eq_false_iff.mp k
        (only_five s m q (good _ (by simp)) h)
      simp [k,e,u]

theorem five_agrees (ht : t ∈ fiveExamples) :
    fiveScore (fiveTree t) = agreement fiveInputs t := by
  apply congrArg List.sum
  refine List.map_congr_left fun s hs => ?_
  rw [trim_overlap hs]
  apply congrArg List.sum
  refine List.map_congr_left fun q m => ?_
  simp [matchesAt,crop_restrict ht q m]

theorem fit_term (s : Tree) (d : ∀ q ∈ withoutFive, Restricts H wrap q → Displays t q)
    (q : Triple) (a : q ∈ withoutFive) :
    matchesAt s H q ≤ if Displays s q ∧ Displays t q then 1 else 0 := by
  unfold matchesAt
  split
  · rename_i z
    rw [ite_eq_left (show Displays s q ∧ Displays t q from ⟨z.1,d _ a z.2⟩)]
    exact Nat.le_refl _
  exact Nat.zero_le _

theorem fit_input (m : s ∈ fiveInputs)
    (d : ∀ q ∈ withoutFive, Restricts H wrap q → Displays t q) :
    matchesInput s H ≤ overlap s t := by
  rw [trim_overlap m]
  exact list_sum_le _ _ _ (fit_term _ d)

theorem recover_flags (qs : List Triple) (f g : Triple → Bool)
    (e : resolution qs f = resolution qs g) : ∀ q ∈ qs, f q = g q := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have a : f q = g q := by rw [← first_bit q qs f,e,first_bit]
    rw [resolution,resolution,a] at e
    intro x m
    rcases List.mem_cons.mp m with rfl|h
    · exact a
    exact ih (by omega) x h

theorem decode_display {q : Triple} (m : q ∈ withoutFive) (e : patternOf s = patternOf t) :
    Displays s q ↔ Displays t q :=
  decide_eq_decide.mp (recover_flags _ _ _ e _ (List.mem_filter.mp m).1)

/-- `lem:five-bound` Every optimizer, including an unresolved candidate, must retain each supported triple of the witness. -/
theorem five_bound (h : Laminar H) :
    fiveScore H ≤ 18 ∧
    (fiveScore H = 18 → ∀ q ∈ withoutFive, Displays fiveV q →
      (∃ s ∈ fiveInputs, Displays s q) → Restricts H wrap q) := by
  obtain ⟨t,⟨v,eq⟩,d⟩ := five_refinement h
  have a := pattern_mem _ v
  rw [eq] at a
  obtain ⟨u,top⟩ := five_checked _ a
  rw [decode_profile] at u top
  have pr := fun s (m : s ∈ fiveInputs) => fit_input m d
  have l : fiveScore H ≤ agreement fiveInputs t := list_sum_le _ _ _ pr
  refine ⟨Nat.le_trans l u,?_⟩
  intro e q mq w b
  obtain ⟨s,sm,sq⟩ := b
  have tq := (decode_display mq (top (by omega))).mpr w
  have mid : matchesInput s H = overlap s t :=
    sum_saturates _ _ _ pr (show agreement fiveInputs t ≤ fiveScore H by omega) _ sm
  rw [trim_overlap sm] at mid
  have z := sum_saturates _ _ _ (fit_term s d) (Nat.le_of_eq mid.symm) q mq
  by_cases k : Restricts H wrap q
  · exact k
  simp [matchesAt,sq,tq,k] at z

end
end TripletPareto
