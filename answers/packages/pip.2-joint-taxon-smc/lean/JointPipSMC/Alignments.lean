module
public import JointPipSMC.Defs

public section

namespace JointPipSMC

private def stepOf {A : Type} (col : Column A) : Step :=
  if col.dropLast.any Option.isSome then
    if col.getLast?.join.isSome then .both else .oldOnly
  else .newOnly

private theorem observed_iff_any {A : Type} (col : Column A) :
    observed col ↔ col.any Option.isSome = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨some x,hx,rfl⟩
  · rintro ⟨x,hx,ho⟩
    cases x with
    | none => simp at ho
    | some a => exact ⟨a,hx⟩

private theorem all_gap {A : Type} (col : Column A) (h : col.any Option.isSome = false) :
    col = List.replicate col.length none := by
  induction col with
  | nil => rfl
  | cons a col ih =>
      cases a
      · simp only [List.any_cons, Option.isSome_none, Bool.false_or] at h
        simpa only [List.length_cons, List.replicate_succ] using congrArg (none :: ·) (ih h)
      · simp at h

private theorem realize_complete {A : Type} (k : ℕ) (new : Alignment A)
    (hn : ∀ col ∈ new, col.length = k + 1 ∧ observed col) :
    realize k (new.map stepOf) (restrictOld new) (readNew new) = some new := by
  induction new with
  | nil => rfl
  | cons col new ih =>
      have htail := ih (fun c hc => hn c (List.mem_cons_of_mem _ hc))
      have ⟨hlen,hob⟩ := hn col (List.mem_cons_self ..)
      cases col using List.reverseRecOn with
      | nil => simp at hlen
      | append_singleton old last =>
          cases last with
          | none =>
              have hstay : old.any Option.isSome = true := by
                simpa [List.any_append] using (observed_iff_any _).mp hob
              simp only [List.map_cons, restrictOld, readNew, List.filterMap_cons] at htail ⊢
              simp only [stepOf, List.dropLast_concat, List.getLast?_concat, Option.join_some,
                Option.isSome_none, hstay, Bool.false_eq_true, ite_true, ite_false,
                realize, htail, Option.map_some]
          | some b =>
              by_cases hstay : old.any Option.isSome = true
              · simp only [List.map_cons, restrictOld, readNew, List.filterMap_cons] at htail ⊢
                simp only [stepOf, List.dropLast_concat, List.getLast?_concat, Option.join_some,
                Option.isSome_some, hstay, ite_true, realize, htail, Option.map_some]
              · have hfalse : old.any Option.isSome = false := Bool.eq_false_of_not_eq_true hstay
                have hwidth : old.length = k := by simpa using hlen
                have heq : old = List.replicate k none := by rw [← hwidth]; exact all_gap _ hfalse
                simp only [List.map_cons, restrictOld, readNew, List.filterMap_cons] at htail ⊢
                simp only [stepOf, List.dropLast_concat, List.getLast?_concat, Option.join_some,
                  hfalse, Bool.false_eq_true, ite_false, realize, htail, Option.map_some]
                rw [heq]

private theorem realized_steps {A : Type} (k : ℕ) (p : List Step)
    (old : Alignment A) (row : List A) (new : Alignment A)
    (hold : ∀ col ∈ old, observed col) (h : realize k p old row = some new) :
    new.map stepOf = p := by
  induction p generalizing old row new with
  | nil =>
      cases old <;> cases row <;> simp [realize] at h
      subst new
      rfl
  | cons s p ih =>
      cases s with
      | oldOnly =>
          cases old with
          | nil => simp [realize] at h
          | cons a old =>
              rw [realize] at h
              obtain ⟨tail,hp,rfl⟩ := Option.map_eq_some_iff.mp h
              have hh := (observed_iff_any a).mp (hold a (List.mem_cons_self ..))
              have ht := ih old row tail (fun c hc => hold c (List.mem_cons_of_mem _ hc)) hp
              simp [stepOf, hh, ht]
      | newOnly =>
          cases row with
          | nil => cases old <;> simp [realize] at h
          | cons b row =>
              rw [realize] at h
              obtain ⟨tail,hp,rfl⟩ := Option.map_eq_some_iff.mp h
              have ht := ih old row tail hold hp
              have hh : (List.replicate k (none : Option A)).any Option.isSome = false := by simp
              simp [stepOf, hh, ht]
      | both =>
          cases old with
          | nil => cases row <;> simp [realize] at h
          | cons a old =>
              cases row with
              | nil => simp [realize] at h
              | cons b row =>
                  rw [realize] at h
                  obtain ⟨tail,hp,rfl⟩ := Option.map_eq_some_iff.mp h
                  have hh := (observed_iff_any a).mp (hold a (List.mem_cons_self ..))
                  have ht := ih old row tail (fun c hc => hold c (List.mem_cons_of_mem _ hc)) hp
                  simp [stepOf, hh, ht]

/-- Each admissible ordered extension is represented by exactly one path. -/
theorem unique_extension_path {A : Type} (k : ℕ) (old new : Alignment A)
    (row : List A) (hold : ∀ col ∈ old, col.length = k ∧ observed col)
    (hnew : ∀ col ∈ new, col.length = k + 1 ∧ observed col)
    (hp : restrictOld new = old) (hr : readNew new = row) :
    ∃! steps, realize k steps old row = some new := by
  refine ⟨new.map stepOf, ?_, fun p hp' => ?_⟩
  · rw [← hp, ← hr]
    exact realize_complete k new hnew
  · exact (realized_steps k p old row new (fun col hc => (hold col hc).2) hp').symm

end JointPipSMC
