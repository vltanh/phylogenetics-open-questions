module
public import QuartetApprox.TreeWordCandidateSoundnessCorrectionsEncoding
public import QuartetApprox.TreeWordEnumerateTuples
@[expose] public section
namespace QuartetApprox.TreeWordCandidateSoundness.Corrections

/-- Literal interleaved label/edge-ID tuple for fixed-length corrections. -/
def editTuple (edits : List (Nat×Nat)) : List Nat := edits.flatMap (fun edit => [edit.1,edit.2])
def editBounds (n E count : Nat) : List Nat := (List.replicate count [n,E]).flatten

@[simp] theorem editTuple_length (edits : List (Nat×Nat)) : (editTuple edits).length=2*edits.length := by
  induction edits with
  | nil => rfl
  | cons edit edits ih => simp only [editTuple,List.flatMap_cons,List.length_append,List.length_cons,
      List.length_nil,List.length_cons] at *; omega

/-- Membership in the exact interleaved Cartesian loops requested by the
frontend, not an abstract finite-enumerability premise. -/
theorem editTuple_mem (n E : Nat) (edits : List (Nat×Nat))
    (bounded : ∀ edit∈edits,edit.1<n ∧ edit.2<E) :
    editTuple edits∈TreeWordEnumerate.tuples (editBounds n E edits.length) := by
  apply (TreeWordEnumerate.mem_tuples _ _).mpr
  induction edits with
  | nil => exact List.Forall₂.nil
  | cons edit edits ih =>
    have head := bounded edit (List.mem_cons_self)
    have tail := ih (fun q hq => bounded q (List.mem_cons_of_mem edit hq))
    change List.Forall₂ (·<·) (edit.1::edit.2::editTuple edits) (n::E::editBounds n E edits.length)
    exact List.Forall₂.cons head.1 (List.Forall₂.cons head.2 tail)

/-- The alternative frontend layout groups all edit labels before edge
IDs; both coordinate orders enumerate the same bounded correction data. -/
theorem separateTuple_mem (n E : Nat) (edits : List (Nat×Nat))
    (bounded : ∀ edit∈edits,edit.1<n ∧ edit.2<E) :
    edits.map Prod.fst++edits.map Prod.snd∈TreeWordEnumerate.tuples
      (List.replicate edits.length n++List.replicate edits.length E) := by
  have coordinate (f : Nat×Nat → Nat) (bound : Nat) (valid : ∀ edit∈edits,f edit<bound) :
      List.Forall₂ (·<·) (edits.map f) (List.replicate edits.length bound) := by
    clear bounded
    induction edits with
    | nil => exact List.Forall₂.nil
    | cons edit edits ih =>
      exact List.Forall₂.cons (valid edit (List.mem_cons_self))
        (ih (fun q hq => valid q (List.mem_cons_of_mem edit hq)))
  apply (TreeWordEnumerate.mem_tuples _ _).mpr
  exact List.rel_append (coordinate Prod.fst n (fun edit he => (bounded edit he).1))
    (coordinate Prod.snd E (fun edit he => (bounded edit he).2))

end QuartetApprox.TreeWordCandidateSoundness.Corrections
