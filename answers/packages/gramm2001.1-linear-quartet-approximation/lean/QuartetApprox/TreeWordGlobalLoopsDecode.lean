module
public import QuartetApprox.TreeWordGlobalLoopsDecodeTuples
@[expose] public section
namespace QuartetApprox.TreeWordGlobal.Loops
open WordProgram TreeWordEnumerate
open TreeWordRelabel (unary)

/-- Every literal tuple-loop invocation supplies the exact bounded
anchors and correction words required by the concrete candidate body. -/
theorem decode (b R r : Nat) (hr : r≤R) (n E : Nat) (tuple : List Nat)
    (file : RegisterFile (registers b R)) (bounded : Bounded tuple (bounds b r n E))
    (indices : Indices (layers b R r hr) tuple file) :
    tuple.length=b+2*r ∧ (∀ i,tupleAnchors b tuple i<n) ∧
      (∀ i,file ((layout b R).anchor i)=unary (tupleAnchors b tuple i)) ∧
      (tupleEdits b r tuple).length=r ∧
      (∀ edit∈tupleEdits b r tuple,edit.1<n ∧ edit.2<E) ∧
      TreeWordCorrection.SourceWords (editSources b R r hr) (tupleEdits b r tuple) file := by
  have len := bounded_tuple_length b r n E tuple bounded
  exact ⟨len,tupleAnchors_lt b r n E tuple bounded,anchor_words b R r hr tuple len file indices,
    tupleEdits_length b r tuple,tupleEdits_bounded b r n E tuple bounded,edit_words b R r hr tuple len file indices⟩

end QuartetApprox.TreeWordGlobal.Loops
