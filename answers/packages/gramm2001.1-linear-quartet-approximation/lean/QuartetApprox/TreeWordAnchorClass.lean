module
public import QuartetApprox.TreeWordClassData
public import QuartetApprox.TreeWordWriteUnary
@[expose] public section
namespace QuartetApprox.TreeWordAnchorClass
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def sources {K b : Nat} (anchor : Fin b → Fin (K+1)) (one two : Fin (K+1)) (e : Finset Nat) :
    List (TreeWordCorrection.EditSource K) :=
  (List.finRange b).map (fun i => (anchor i,if i.val∈e then one else two))
def program {K b : Nat} (layout : TreeWordCorrection.Layout K)
    (anchor : Fin b → Fin (K+1)) (one two : Fin (K+1)) (e : Finset Nat) :=
  sequence (TreeWordWriteUnary.program 3 3 layout.location)
    (TreeWordCorrection.program layout (sources anchor one two e))
def clock (b S : Nat) := (41*b+12)*(S+1)

theorem source_words {K b : Nat} (anchor : Fin b → Fin (K+1)) (one two : Fin (K+1))
    (e : Finset Nat) (labels : Fin b → Nat) (r : RegisterFile K)
    (saved : ∀ i,r (anchor i)=unary (labels i)) (h1 : r one=unary 1) (h2 : r two=unary 2) :
    TreeWordCorrection.SourceWords (sources anchor one two e) (TreeWordClassData.anchorEdits labels e) r := by
  rw [TreeWordCorrection.SourceWords,sources,TreeWordClassData.anchorEdits,
    List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
  intro i _
  refine ⟨saved i,?_⟩
  by_cases h : i.val∈e <;> simp only [h,ite_true,ite_false,TreeWordClassData.anchorClass]
  · exact h1
  · exact h2

/-- Actual unary comparisons against the saved anchor tuple distinguish
its two fixed edge classes from the fresh-label sentinel3. -/
theorem runs_anchor {K b : Nat} (layout : TreeWordCorrection.Layout K)
    (anchor : Fin b → Fin (K+1)) (one two : Fin (K+1)) (e : Finset Nat)
    (valid : TreeWordCorrection.WellFormed layout (sources anchor one two e))
    (labels : Fin b → Nat) (x S : Nat) (threeS : 3 ≤ S) (r : RegisterFile K)
    (small : WordBound S r) (query : r layout.query=unary x)
    (saved : ∀ i,r (anchor i)=unary (labels i)) (h1 : r one=unary 1) (h2 : r two=unary 2) :
    (program layout anchor one two e).Runs (clock b S) r (fun final =>
      final layout.location=unary (TreeWordCorrection.result x 3 (TreeWordClassData.anchorEdits labels e)) ∧
      final layout.query=r layout.query ∧ StreamFrame (TreeWordCorrection.writes layout) final r ∧
      WordBound S final) := by
  have data := source_words anchor one two e labels r saved h1 h2
  obtain ⟨first,hfirst,heq,hsmall⟩ := TreeWordWriteUnary.runs_write 3 3 layout.location S threeS r small
  have firstFrame : StreamFrame (TreeWordCorrection.writes layout) first.registers r := by
    intro i hi
    rw [heq,Function.update_of_ne (TreeWordCorrection.clean_ne_location hi)]
  have firstQuery : first.registers layout.query=unary x :=
    (firstFrame layout.query valid.query_clean).trans query
  have firstData := data.frame valid.sources_clean firstFrame
  have firstLoc : first.registers layout.location=unary 3 := by
    simp only [heq,Function.update_self,show (3 : Fin 4).val=3 from rfl]
  obtain ⟨final,hcorr,hloc,hquery,hdata,hframe,hfinalSmall⟩ := TreeWordCorrection.runs_program layout
    (sources anchor one two e) valid (TreeWordClassData.anchorEdits labels e) x 3 S first.registers
      hsmall firstQuery firstData firstLoc
  have he := sequence_eval (TreeWordWriteUnary.program 3 3 layout.location)
    (TreeWordCorrection.program layout (sources anchor one two e)) _ _ _ _ _ hfirst hcorr
  have hr : (program layout anchor one two e).Runs
      (10*(S+1)+(41*(sources anchor one two e).length+1)*(S+1)+1) r (fun final =>
        final layout.location=unary (TreeWordCorrection.result x 3 (TreeWordClassData.anchorEdits labels e)) ∧
        final layout.query=r layout.query ∧ StreamFrame (TreeWordCorrection.writes layout) final r ∧
        WordBound S final) := by
    refine ⟨_,he,hloc,hquery.trans (firstFrame layout.query valid.query_clean),?_,hfinalSmall⟩
    intro i hi
    exact (hframe i hi).trans (firstFrame i hi)
  exact hr.mono (by simp only [sources,List.length_map,List.length_finRange,clock]; nlinarith)

theorem program_finite {K b : Nat} (layout : TreeWordCorrection.Layout K)
    (anchor : Fin b → Fin (K+1)) (one two : Fin (K+1)) (e : Finset Nat) :
    Finite (Control (program layout anchor one two e)) := by
  letI := TreeWordCorrection.programFintype layout (sources anchor one two e)
  infer_instance

end QuartetApprox.TreeWordAnchorClass
