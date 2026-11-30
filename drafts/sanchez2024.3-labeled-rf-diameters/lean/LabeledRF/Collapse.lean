import LabeledRF.Words

namespace LabeledRF

theorem WordTrace.«prefix» {a b : List Bool} {k f : Nat}
    (h : WordTrace a b k f) («prefix» : List Bool) :
    WordTrace («prefix» ++ a) («prefix» ++ b) k f := by
  induction h with
  | refl a => exact WordTrace.refl _
  | @contract p s x target contractions flips tail ih =>
      have ih' : WordTrace ((«prefix» ++ p) ++ x :: s) («prefix» ++ target) contractions flips := by
        simpa only [List.append_assoc] using ih
      simpa only [List.append_assoc] using WordTrace.contract («prefix» ++ p) s x ih'
  | @flip p s x y target contractions flips different tail ih =>
      have ih' : WordTrace ((«prefix» ++ p) ++ y :: s) («prefix» ++ target) contractions flips := by
        simpa only [List.append_assoc] using ih
      simpa only [List.append_assoc] using WordTrace.flip («prefix» ++ p) s x y different ih'

theorem WordTrace.trans {a b c : List Bool} {k f k' f' : Nat}
    (h : WordTrace a b k f) (h' : WordTrace b c k' f') :
    WordTrace a c (k + k') (f + f') := by
  induction h with
  | refl a => simpa using h'
  | contract p s x tail ih =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        WordTrace.contract p s x (ih h')
  | flip p s x y different tail ih =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        WordTrace.flip p s x y different (ih h')

/-- Constructively merge a nonempty binary word to the chosen color using
exactly one contraction per removed vertex and one flip per opposite run. -/
theorem word_collapse_exact (word : List Bool) (color : Bool) (hne : word ≠ []) :
    WordTrace word [color] (word.length - 1) (runs (!color) word) := by
  induction word generalizing color with
  | nil => exact False.elim (hne rfl)
  | cons x tail ih =>
      cases tail with
      | nil =>
          by_cases hx : x = color
          · subst x
            simpa [runs] using WordTrace.refl [color]
          · have h := WordTrace.flip [] [] x color hx (WordTrace.refl [color])
            cases x <;> cases color <;> simp_all [runs]
      | cons y tail =>
          have ht := ih color (by simp)
          by_cases hxy : x = y
          · subst y
            have h := WordTrace.contract [] tail x ht
            simpa only [List.nil_append, List.length_cons, runs,
              and_not_self, if_false, Nat.add_zero, Nat.add_sub_cancel] using h
          · by_cases hx : x = color
            · subst x
              have hp := WordTrace.«prefix» ht [color]
              have hc := WordTrace.contract [] [] color (WordTrace.refl [color])
              have h := WordTrace.trans hp hc
              cases color <;> cases y <;>
                simp_all [runs, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            · have hy : y = color := by
                cases x <;> cases y <;> cases color <;> simp_all
              subst y
              have hc := WordTrace.contract [] tail color ht
              have h := WordTrace.flip [] (color :: tail) x color hx hc
              cases x <;> cases color <;>
                simp_all [runs, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end LabeledRF
