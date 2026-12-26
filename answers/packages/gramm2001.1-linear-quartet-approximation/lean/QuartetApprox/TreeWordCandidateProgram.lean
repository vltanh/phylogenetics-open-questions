module
public import QuartetApprox.TreeWordCandidateBounds
public import QuartetApprox.TreeWordCandidateSoundnessValid
@[expose] public section
namespace QuartetApprox.TreeWordCandidate
open WordProgram TreeWordClasses TreeWordLocalCollection
open TreeWordRelabel (unary)
set_option maxRecDepth 16000
set_option synthInstance.maxSize 60000

def tupleWork {K b : Nat} (l : TreeWordClasses.Layout K b) : Fin 2 → Fin (K+1) :=
  fun i => l.slot (![12,13] i)
def program {K b : Nat} (l : TreeWordClasses.Layout K b) (loop : Fin 3 → Fin (K+1))
    (backend installer : Machine) (T : Tree Nat) (sources : List (TreeWordCorrection.EditSource K))
    (locals anchors : Fin (K+1)) :=
  sequence (TreeWordLocalCollection.program l loop backend T sources locals)
    (sequence (TreeWordTuplePayload.program l.anchor anchors (tupleWork l))
      (TreeWordInstallerCall.program installer l.slot anchors locals))
def clock (b : Nat) (T : Tree Nat) (count n CB dB CI dI S : Nat) :=
  TreeWordLocalCollection.clock b T count n CB dB S+
    ((b*(20*(S+1)+1)+1)+TreeWordInstallerCall.clock CI dI S+1)+1
def Frame {K b : Nat} (l : TreeWordClasses.Layout K b) (loop : Fin 3 → Fin (K+1))
    (locals anchors : Fin (K+1)) (final reference : RegisterFile K) : Prop :=
  ∀ j,LoopProtected l loop j → j≠locals → j≠anchors → final j=reference j

/-- One complete candidate uses literal class arrays, the implemented
min-cut machine, saved input anchors and the implemented installer. -/
theorem candidate_runs {K b : Nat} (l : TreeWordClasses.Layout K b) (h : TreeWordClasses.WellFormed l)
    (loop : Fin 3 → Fin (K+1)) (g : LoopWellFormed l loop)
    (backend installer : Machine) (CB dB CI dI : Nat)
    (backendSpec : TreeWordLocalBackend.Spec backend CB dB)
    (T : Tree Nat) (valid : onLabels b T) (installerSpec : TreeWordInstallerCall.Spec b T installer CI dI)
    (sources : List (TreeWordCorrection.EditSource K)) (safe : LoopSources l loop sources)
    (edits : List (Nat×Nat)) (bounded : ∀ edit∈edits,edit.2<(edgeNames T).length)
    (n S : Nat) (anchors : Fin b → Nat) (ordered : StrictMono anchors) (hn : ∀ i,anchors i<n) (data : Profile)
    (r : RegisterFile K) (small : WordBound S r) (input : r l.profile=inputCode 3 n data)
    (anchorWords : ∀ i,r (l.anchor i)=unary (anchors i)) (one : r l.one=unary 1) (two : r l.two=unary 2)
    (editWords : TreeWordCorrection.SourceWords sources edits r) (boundWord : r (loop 0)=unary n)
    (localReg anchorReg : Fin (K+1)) (different : localReg≠anchorReg)
    (localProtected : LoopProtected l loop localReg) (anchorProtected : LoopProtected l loop anchorReg)
    (localOutsideSaved : ∀ i,localReg≠l.saved i) (localOutsideLoop : ∀ i,localReg≠loop i)
    (anchorOutsideSaved : ∀ i,anchorReg≠l.saved i)
    (sourcesLocal : ∀ source∈sources,source.1≠localReg ∧ source.2≠localReg)
    (localEmpty : r localReg=[]) (anchorEmpty : r anchorReg=[])
    (memorySize : memory b T (inputCode 3 n data).length≤S) :
    let B := TreeWordTemplate.rename (TreeWordTemplate.anchorLabel anchors) T
    let extra := TreeWordClassData.extra n anchors T
    let loc := TreeWordClassData.placement anchors T (indexFunction anchors T data edits bounded)
    (program l loop backend installer T sources localReg anchorReg).Runs
      (clock b T sources.length n CB dB CI dI S) r (fun final =>
        ∃ N : Fin (edgeNames T).length → Tree Nat,
          (∀ i,GoodLocal B extra loc (completeRequests n data) (actualEdge anchors T i) (N i)) ∧
          final (l.slot 0)=outputCode (TreeWordInstallerCall.result T anchors (localFamily anchors T N)) ∧
          onLabels n (TreeWordInstallerCall.result T anchors (localFamily anchors T N)) ∧
          WordBound S final ∧ Frame l loop localReg anchorReg final r) := by
  let L := (inputCode 3 n data).length
  have nL : n≤L := input_length n data
  have capacity : 5*n≤S := (memory_classes b T n L nL).trans memorySize
  have threeS : 3≤S := (memory_three b T L).trans memorySize
  have edgeS : (edgeNames T).length≤S := (memory_edges b T L).trans memorySize
  have treeSize : 3*(n+2)^2≤S := (memory_tree b T n L nL).trans memorySize
  obtain ⟨collected,hcollect,N,hgood,hlocalArray,hcollectSmall,hcollectFrame⟩ :=
    collection_runs l h loop g backend CB dB backendSpec T valid sources safe edits bounded n S anchors ordered hn
      capacity threeS edgeS data r small input anchorWords one two editWords boundWord localReg localProtected
      localOutsideSaved localOutsideLoop sourcesLocal localEmpty ((base_memory b T L).trans memorySize)
      treeSize ((memory_collection b T n L nL).trans memorySize)
  have tupleWorkInj : Function.Injective (tupleWork l) :=
    h.slot_injective.comp (by decide : Function.Injective (fun i : Fin 2 => (![12,13] i : Fin 32)))
  have anchorOut (i : Fin 32) : anchorReg≠l.slot i := anchorProtected.1.2.2 i
  have localOut (i : Fin 32) : localReg≠l.slot i := localProtected.1.2.2 i
  have tupleTargetClean (i : Fin 2) : anchorReg≠tupleWork l i := anchorOut _
  have tupleSourceClean (i : Fin b) : l.anchor i≠anchorReg ∧ ∀ j,l.anchor i≠tupleWork l j :=
    ⟨(anchorOutsideSaved (.inr i)).symm,fun j => h.anchor_outside i _⟩
  have collectedAnchors (i : Fin b) : collected.registers (l.anchor i)=unary (anchors i) :=
    (hcollectFrame (l.anchor i) (loopProtected_anchor h g i) (localOutsideSaved (.inr i)).symm).trans (anchorWords i)
  have collectedEmpty : collected.registers anchorReg=[] :=
    (hcollectFrame anchorReg anchorProtected different.symm).trans anchorEmpty
  obtain ⟨prepared,hprepare,hanchorArray,hprepareSmall,hprepareFrame⟩ := TreeWordTuplePayload.payload_runs l.anchor anchorReg
    (tupleWork l) tupleWorkInj tupleTargetClean tupleSourceClean anchors n S hn collected.registers hcollectSmall
      collectedAnchors collectedEmpty ((memory_anchors b T n L nL).trans memorySize)
  let family := localFamily anchors T N
  have preparedLocals : prepared.registers localReg=encodeWords ((edgeNames T).map
      (fun e => outputCode (family (e.image (TreeWordTemplate.anchorLabel anchors))))) := by
    have hnot : localReg∉TreeWordTuplePayload.writes anchorReg (tupleWork l) := by
      simp only [TreeWordTuplePayload.writes,Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨different,localOut 12,localOut 13⟩
    rw [hprepareFrame localReg hnot,hlocalArray]
    exact storedWords_family anchors ordered.injective T valid N
  have candidateValid : onLabels n (TreeWordInstallerCall.result T anchors family) :=
    TreeWordCandidateSoundness.indexed_valid n anchors ordered.injective hn T valid
      (indexFunction anchors T data edits bounded) (completeRequests n data) N hgood
  have candidateSize : (outputCode (TreeWordInstallerCall.result T anchors family)).length≤S :=
    (outputCode_polynomial n _ candidateValid).trans ((by gcongr; omega : 3*(n+1)^2≤3*(n+2)^2).trans treeSize)
  have wireSize : (TreeWordInstall.wire T anchors family).length≤S :=
    (installer_wire_memory T valid anchors ordered.injective n L nL hn _ Finset.sdiff_subset _ N
      (fun i => (hgood i).1)).trans memorySize
  obtain ⟨installed,hinstall,houtput,hinstallSmall,hinstallFrame⟩ := TreeWordInstallerCall.runs_install T installer CI dI
    installerSpec l.slot h.slot_injective anchorReg localReg different.symm anchorOut localOut anchors family S
    prepared.registers hanchorArray preparedLocals wireSize candidateSize hprepareSmall
  have htail := sequence_eval (TreeWordTuplePayload.program l.anchor anchorReg (tupleWork l))
    (TreeWordInstallerCall.program installer l.slot anchorReg localReg) _ _ _ _ _ hprepare hinstall
  have hall := sequence_eval (TreeWordLocalCollection.program l loop backend T sources localReg)
    (sequence (TreeWordTuplePayload.program l.anchor anchorReg (tupleWork l))
      (TreeWordInstallerCall.program installer l.slot anchorReg localReg)) _ _ _ _ _ hcollect htail
  refine ⟨_,hall,N,hgood,houtput,candidateValid,hinstallSmall,?_⟩
  intro j hj hl ha
  change installed.registers j=r j
  have hjs (i : Fin 32) : j≠l.slot i := hj.1.2.2 i
  rw [hinstallFrame j (by rintro ⟨i,hi⟩; exact hjs i hi.symm)]
  have hnot : j∉TreeWordTuplePayload.writes anchorReg (tupleWork l) := by
    simp only [TreeWordTuplePayload.writes,Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨ha,hjs 12,hjs 13⟩
  rw [hprepareFrame j hnot]
  exact hcollectFrame j hj hl

end QuartetApprox.TreeWordCandidate
