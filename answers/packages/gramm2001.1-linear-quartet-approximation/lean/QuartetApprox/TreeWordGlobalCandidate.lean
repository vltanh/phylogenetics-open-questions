module
public import QuartetApprox.TreeWordGlobalLayout
@[expose] public section
namespace QuartetApprox.TreeWordGlobal
open WordProgram TreeWordClasses TreeWordLocalCollection
open TreeWordRelabel (unary)
set_option maxRecDepth 16000
set_option synthInstance.maxSize 60000

theorem sourceWords_congr {K : Nat} (sources : List (TreeWordCorrection.EditSource K)) (edits : List (Nat×Nat))
    (r final : RegisterFile K) (data : TreeWordCorrection.SourceWords sources edits r)
    (same : ∀ source∈sources,final source.1=r source.1 ∧ final source.2=r source.2) :
    TreeWordCorrection.SourceWords sources edits final := by
  induction data with
  | nil => exact List.Forall₂.nil
  | @cons source edit sources edits head tail ih =>
    have hs := same source List.mem_cons_self
    exact List.Forall₂.cons ⟨hs.1.trans head.1,hs.2.trans head.2⟩
      (ih (by intro s hs; exact same s (List.mem_cons_of_mem _ hs)))

def clearBuffers (b R : Nat) := TreeWordClearList.program [localBuffer b R,anchorBuffer b R]
def candidateProgram (b R count : Nat) (countR : count≤R) (backend installer : Machine) (T : Tree Nat) :=
  sequence (clearBuffers b R) (TreeWordCandidate.program (layout b R) (loop b R) backend installer T
    (editSources b R count countR) (localBuffer b R) (anchorBuffer b R))
def candidateClock (b R count n CB dB CI dI S : Nat) (T : Tree Nat) :=
  2*(S+3)+1+TreeWordCandidate.clock b T count n CB dB CI dI S+1

theorem candidate_runs (b R count : Nat) (countR : count≤R)
    (backend installer : Machine) (CB dB CI dI : Nat) (backendSpec : TreeWordLocalBackend.Spec backend CB dB)
    (T : Tree Nat) (valid : onLabels b T) (installerSpec : TreeWordInstallerCall.Spec b T installer CI dI)
    (edits : List (Nat×Nat)) (bounded : ∀ edit∈edits,edit.2<(edgeNames T).length)
    (n S : Nat) (anchors : Fin b → Nat) (ordered : StrictMono anchors) (hn : ∀ i,anchors i<n) (data : Profile)
    (r : RegisterFile (registers b R)) (small : WordBound S r)
    (input : r (layout b R).profile=inputCode 3 n data)
    (anchorWords : ∀ i,r ((layout b R).anchor i)=unary (anchors i))
    (one : r (layout b R).one=unary 1) (two : r (layout b R).two=unary 2)
    (editWords : TreeWordCorrection.SourceWords (editSources b R count countR) edits r)
    (boundWord : r (loop b R 0)=unary n)
    (memorySize : TreeWordCandidate.memory b T (inputCode 3 n data).length ≤ S) :
    let B := TreeWordTemplate.rename (TreeWordTemplate.anchorLabel anchors) T
    let extra := TreeWordClassData.extra n anchors T
    let loc := TreeWordClassData.placement anchors T (indexFunction anchors T data edits bounded)
    (candidateProgram b R count countR backend installer T).Runs (candidateClock b R count n CB dB CI dI S T) r
      (fun final => ∃ N : Fin (edgeNames T).length → Tree Nat,
        (∀ i,GoodLocal B extra loc (completeRequests n data) (actualEdge anchors T i) (N i)) ∧
        final (slot b R 0)=outputCode (TreeWordInstallerCall.result T anchors (localFamily anchors T N)) ∧
        onLabels n (TreeWordInstallerCall.result T anchors (localFamily anchors T N)) ∧ WordBound S final ∧
        TreeWordCandidate.Frame (layout b R) (loop b R) (localBuffer b R) (anchorBuffer b R) final r) := by
  let l := layout b R
  let lp := loop b R
  let a := localBuffer b R
  let c := anchorBuffer b R
  have aRange : 54≤a.val ∧ a.val≤55 := by change 54≤54 ∧ 54≤55; decide
  have cRange : 54≤c.val ∧ c.val≤55 := by change 54≤55 ∧ 55≤55; decide
  have different : a≠c := by intro he; have hv := congrArg Fin.val he; change 54=55 at hv; omega
  obtain ⟨cleared,hclear,hcleareq,hsmall⟩ := TreeWordClearList.runs_clear [a,c] S r small
  have frame (j : Fin (registers b R+1)) (ha : j≠a) (hc : j≠c) : cleared.registers j=r j := by
    rw [hcleareq,TreeWordClearList.registers_at]
    simp [ha,hc]
  have hs (i : Fin 7 ⊕ Fin b) : cleared.registers (l.saved i)=r (l.saved i) :=
    frame _ (buffer_outside_saved b R a aRange i).symm
      (buffer_outside_saved b R c cRange i).symm
  have hinput : cleared.registers l.profile=inputCode 3 n data := (hs (.inl 0)).trans input
  have hanchors (i : Fin b) : cleared.registers (l.anchor i)=unary (anchors i) := (hs (.inr i)).trans (anchorWords i)
  have hone : cleared.registers l.one=unary 1 := (hs (.inl 4)).trans one
  have htwo : cleared.registers l.two=unary 2 := (hs (.inl 5)).trans two
  have hbound : cleared.registers (lp 0)=unary n := (frame _
    (buffer_outside_loop b R a aRange.1 0).symm (buffer_outside_loop b R c cRange.1 0).symm).trans boundWord
  have hedits := sourceWords_congr (editSources b R count countR) edits r cleared.registers editWords (by
    intro source hsource
    have hclean := editSources_buffers b R count countR source hsource
    exact ⟨frame _ hclean.1.1 hclean.2.1,frame _ hclean.1.2 hclean.2.2⟩)
  have hemptyA : cleared.registers a=[] := by rw [hcleareq,TreeWordClearList.registers_at]; simp
  have hemptyC : cleared.registers c=[] := by rw [hcleareq,TreeWordClearList.registers_at]; simp
  have hr := TreeWordCandidate.candidate_runs l (layout_valid b R) lp (loop_valid b R) backend installer CB dB CI dI
    backendSpec T valid installerSpec (editSources b R count countR) (editSources_safe b R count countR) edits bounded
    n S anchors ordered hn data cleared.registers hsmall hinput hanchors hone htwo hedits hbound a c different
    (loopProtected_ge54 b R a aRange.1) (loopProtected_ge54 b R c cRange.1)
    (buffer_outside_saved b R a aRange) (buffer_outside_loop b R a aRange.1)
    (buffer_outside_saved b R c cRange)
    (fun source hs => (editSources_buffers b R count countR source hs).1) hemptyA hemptyC memorySize
  obtain ⟨final,hcandidate,N,hgood,houtput,hvalid,hfinalSmall,hfinalFrame⟩ := hr
  have hall := sequence_eval (clearBuffers b R) (TreeWordCandidate.program l lp backend installer T
    (editSources b R count countR) a c) _ _ _ _ _ hclear hcandidate
  have lengthSources : (editSources b R count countR).length=count := by simp [editSources]
  rw [lengthSources] at hall
  refine ⟨_,hall,N,hgood,houtput,hvalid,hfinalSmall,?_⟩
  intro j hj ha hc
  change final.registers j=r j
  exact (hfinalFrame j hj ha hc).trans (frame j ha hc)

end QuartetApprox.TreeWordGlobal
