module
public import QuartetApprox.TreeWordCandidateSoundnessCorrectionsTuples
public import QuartetApprox.TreeWordBackboneWitness
@[expose] public section
namespace QuartetApprox.TreeWordCandidateSoundness.Corrections
open TreeWordTemplate TreeWordClassData

theorem extra_eq_anchors {b : Nat} (n : Nat) (anchor : Fin b → Nat) (T : Tree Nat)
    (valid : onLabels b T) : extra n anchor T=Finset.range n\(List.ofFn anchor).toFinset := by
  unfold extra
  have hc : clade (rename (anchorLabel anchor) T)=(List.ofFn anchor).toFinset := by
    ext x
    rw [mem_clade,List.mem_toFinset]
    exact (actual_labels anchor T valid).mem_iff
  rw [hc]

/-- The actual source good branch appears in the fixed-template, bounded
numeric correction loops and has the exact original true placements. -/
theorem enumerated_numeric_witness (n b R : Nat) (hb : 2≤b) (hn : 2*b≤n)
    (t : Tree Nat) (valid : onLabels n t) (data : Profile) (C : ℚ)
    (density : (score 3 n data t : ℚ)≤C*(n:ℚ)^2) (rounding : 12*(b:ℚ)^2*C≤R) :
    ∃ anchor : Fin b → Nat,StrictMono anchor ∧ (∀ i,anchor i<n) ∧
      List.ofFn anchor∈TreeWordEnumerate.tuples (List.replicate b n) ∧
      ∃ T∈backboneTrees (List.range b) b,onLabels b T ∧
        prune (fun x => decide (x∈(List.ofFn anchor).toFinset)) t=some (rename (anchorLabel anchor) T) ∧
        (∀ e∈edgeNames (rename (anchorLabel anchor) T),
          (attachmentGroup (List.ofFn anchor).toFinset t e).card≤4*((n+b-1)/b)) ∧
        ∃ numeric : List (Nat×Nat),numeric.length≤R ∧
          ∃ bounded : ∀ edit∈numeric,edit.2<(edgeNames T).length,
            (∀ edit∈numeric,edit.1<n) ∧
            editTuple numeric∈TreeWordEnumerate.tuples (editBounds n (edgeNames T).length numeric.length) ∧
            ∀ x∈extra n anchor T,
              placement anchor T (TreeWordClasses.indexFunction anchor T data numeric bounded) x=
                truePlace (List.ofFn anchor).toFinset x t := by
  obtain ⟨anchor,ordered,anchorBound,anchorTuple,T,templateMem,templateValid,
      pruned,groups,edits,member,correct⟩ :=
    TreeWordBackbone.enumerated_fixed_witness n b R hb hn t valid data C density rounding
  have member' : edits∈correctionEdits (extra n anchor T) (edgeNames (rename (anchorLabel anchor) T)) R := by
    simpa only [extra_eq_anchors n anchor T templateValid] using member
  have correct' : ∀ x∈extra n anchor T,
      patchPlacement (predict data (rename (anchorLabel anchor) T)) edits x=
        truePlace (List.ofFn anchor).toFinset x t := by
    simpa only [extra_eq_anchors n anchor T templateValid] using correct
  obtain ⟨numeric,_len,length,bounded,labelBound,_decoded,locations⟩ :=
    numeric_witness n R anchor ordered T templateValid data
      (fun x => truePlace (List.ofFn anchor).toFinset x t) edits member' correct'
  refine ⟨anchor,ordered,anchorBound,anchorTuple,T,templateMem,templateValid,pruned,groups,
    numeric,length,bounded,labelBound,?_,locations⟩
  exact editTuple_mem n (edgeNames T).length numeric (fun edit he => ⟨labelBound edit he,bounded edit he⟩)

end QuartetApprox.TreeWordCandidateSoundness.Corrections
