module
public import QuartetApprox.TreeWordClassesLoop
public import QuartetApprox.TreeWordLocalFamily
@[expose] public section
namespace QuartetApprox.TreeWordLocalCollection
open WordProgram
open TreeWordRelabel (unary)
open TreeWordClasses
set_option maxRecDepth 12000
set_option synthInstance.maxSize 30000

def pipelineProgram {K b : Nat} (l : TreeWordClasses.Layout K b) (loop : Fin 3 → Fin (K+1))
    (M : Machine) (t : Tree Nat) (e : Finset Nat) (sources : List (TreeWordCorrection.EditSource K))
    (acc : Fin (K+1)) :=
  sequence (loopProgram l loop t e sources)
    (sequence (TreeWordLocalBackend.program M l.slot l.profile) (TreeWordLocalStore.program l.slot acc))
def pipelineClock (b : Nat) (t : Tree Nat) (count n C d S : Nat) :=
  loopClock b t count n S+(TreeWordLocalBackend.clock C d S+20*(S+1)+1)+1
def PipelineFrame {K b : Nat} (l : TreeWordClasses.Layout K b) (loop : Fin 3 → Fin (K+1))
    (acc : Fin (K+1)) (final reference : RegisterFile K) : Prop :=
  ∀ j,LoopProtected l loop j → j≠acc → final j=reference j

theorem PipelineFrame.refl {K b : Nat} (l : TreeWordClasses.Layout K b) (loop : Fin 3 → Fin (K+1))
    (acc : Fin (K+1)) (r : RegisterFile K) : PipelineFrame l loop acc r r := by intro _ _ _; rfl
theorem PipelineFrame.trans {K b : Nat} {l : TreeWordClasses.Layout K b} {loop : Fin 3 → Fin (K+1)}
    {acc : Fin (K+1)} {a c z : RegisterFile K}
    (h : PipelineFrame l loop acc a c) (g : PipelineFrame l loop acc c z) : PipelineFrame l loop acc a z := by
  intro i hi ha
  exact (h i hi ha).trans (g i hi ha)

theorem sourceWords_pipeline_frame {K b : Nat} (l : TreeWordClasses.Layout K b)
    (loop : Fin 3 → Fin (K+1)) (acc : Fin (K+1))
    (sources : List (TreeWordCorrection.EditSource K)) (edits : List (Nat×Nat))
    (reference final : RegisterFile K) (safe : LoopSources l loop sources)
    (sourceAcc : ∀ source∈sources,source.1≠acc ∧ source.2≠acc)
    (data : TreeWordCorrection.SourceWords sources edits reference) (frame : PipelineFrame l loop acc final reference) :
    TreeWordCorrection.SourceWords sources edits final := by
  induction data with
  | nil => exact List.Forall₂.nil
  | @cons source edit sources edits head tail ih =>
    have hs := safe source List.mem_cons_self
    have ha := sourceAcc source List.mem_cons_self
    exact List.Forall₂.cons ⟨(frame source.1 hs.1 ha.1).trans head.1,(frame source.2 hs.2 ha.2).trans head.2⟩
      (ih (by intro s hs; exact safe s (List.mem_cons_of_mem _ hs))
        (by intro s hs; exact sourceAcc s (List.mem_cons_of_mem _ hs)))

theorem pipeline_runs {K b : Nat} (l : TreeWordClasses.Layout K b) (h : TreeWordClasses.WellFormed l)
    (loop : Fin 3 → Fin (K+1)) (g : LoopWellFormed l loop)
    (M : Machine) (C d : Nat) (backend : TreeWordLocalBackend.Spec M C d)
    (t : Tree Nat) (valid : onLabels b t) (e : Finset Nat) (he : e∈edgeNames t)
    (sources : List (TreeWordCorrection.EditSource K)) (safe : LoopSources l loop sources)
    (edits : List (Nat×Nat)) (bounded : ∀ edit∈edits,edit.2<(edgeNames t).length)
    (n S : Nat) (labels : Fin b → Nat) (ordered : StrictMono labels) (hn : ∀ i,labels i<n)
    (capacity : 5*n≤S) (threeS : 3≤S) (edgeS : (edgeNames t).length≤S) (data : Profile)
    (r : RegisterFile K) (small : WordBound S r) (input : r l.profile=inputCode 3 n data)
    (anchorWords : ∀ i,r (l.anchor i)=unary (labels i)) (one : r l.one=unary 1) (two : r l.two=unary 2)
    (editWords : TreeWordCorrection.SourceWords sources edits r) (boundWord : r (loop 0)=unary n)
    (acc : Fin (K+1)) (accProtected : LoopProtected l loop acc)
    (wireSize : 100*((inputCode 3 n data).length+1)^2 ≤ S) (treeSize : 3*(n+2)^2 ≤ S)
    (room : (r acc).length+(2*(3*(n+2)^2)+1) ≤ S) :
    let B := TreeWordTemplate.rename (TreeWordTemplate.anchorLabel labels) t
    let extra := TreeWordClassData.extra n labels t
    let loc := TreeWordClassData.placement labels t (indexFunction labels t data edits bounded)
    let actual := e.image (TreeWordTemplate.anchorLabel labels)
    (pipelineProgram l loop M t e sources acc).Runs (pipelineClock b t sources.length n C d S) r
      (fun final => ∃ N : Tree Nat,(QuartetApprox.labels N).Perm (TreeWordLocalInput.vertices extra loc actual) ∧
        MinCut.RecursiveMinCut (TreeWordLocalInput.requests B extra loc (completeRequests n data) actual) N ∧
        final acc=encodeWord (outputCode N)++r acc ∧ WordBound S final ∧ PipelineFrame l loop acc final r) := by
  let B := TreeWordTemplate.rename (TreeWordTemplate.anchorLabel labels) t
  let extra := TreeWordClassData.extra n labels t
  let loc := TreeWordClassData.placement labels t (indexFunction labels t data edits bounded)
  let actual := e.image (TreeWordTemplate.anchorLabel labels)
  have ha : actual∈edgeNames B := by
    rw [TreeWordTemplate.edgeNames_rename]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  have sub : extra⊆Finset.range n := Finset.sdiff_subset
  obtain ⟨classified,hclasses,harray,hclassAcc,hclassSmall,hclassFrame⟩ := loop_runs l h loop g t valid e he
    sources safe edits bounded n S labels ordered hn capacity threeS edgeS data r small input anchorWords one two editWords boundWord
  have hinput : classified.registers l.profile=inputCode 3 n data :=
    (hclassFrame l.profile (loopProtected_core h g 0 (by decide) (by decide) (by decide) (by decide))).trans input
  have harray' : classified.registers (l.slot 15)=encodeWords
      (TreeWordClassAt.words (TreeWordRouteData.classes B extra loc actual n)) := by
    rw [harray]
    exact classPrefix_source n labels t data edits bounded e
  have localWireSize : (TreeWordLocalInput.inputWord B extra loc (completeRequests n data) actual).length ≤ S :=
    (TreeWordLocalInput.complete_input_length n data B extra sub loc actual).trans wireSize
  obtain ⟨solved,hsolved,N,hlabels,hrecursive,hcode,hsolvedSmall,hsolvedFrame⟩ :=
    TreeWordLocalBackend.runs_local M C d backend l.slot h.slot_injective l.profile (h.core_outside 0)
      B extra loc actual ha n S sub (by omega) data classified.registers hinput harray' hclassSmall localWireSize treeSize
  have accOutside (i : Fin 32) : acc≠l.slot i := accProtected.1.2.2 i
  have haSolved : solved.registers acc=r acc :=
    (hsolvedFrame acc (by rintro ⟨i,hi⟩; exact accOutside i hi.symm)).trans (hclassFrame acc accProtected)
  have outputSize : (outputCode N).length ≤ 3*(n+2)^2 := TreeWordLocalBackend.output_size n extra sub loc actual N hlabels
  have storeSpace : (encodeWord (solved.registers (l.slot 0))++solved.registers acc).length ≤ S := by
    rw [hcode,haSolved,List.length_append,encodeWord_length]
    omega
  obtain ⟨stored,hstore,hstored,hstoredSmall,hstoredFrame⟩ := TreeWordLocalStore.runs_store l.slot h.slot_injective
    acc accOutside S solved.registers hsolvedSmall storeSpace
  have htail := sequence_eval (TreeWordLocalBackend.program M l.slot l.profile)
    (TreeWordLocalStore.program l.slot acc) _ _ _ _ _ hsolved hstore
  have hall := sequence_eval (loopProgram l loop t e sources)
    (sequence (TreeWordLocalBackend.program M l.slot l.profile) (TreeWordLocalStore.program l.slot acc))
    _ _ _ _ _ hclasses htail
  refine ⟨_,hall,N,hlabels,hrecursive,?_,hstoredSmall,?_⟩
  · change stored.registers acc= _
    rw [hstored,hcode,haSolved]
  · intro j hj hja
    change stored.registers j=r j
    have hjs (i : Fin 32) : j≠l.slot i := hj.1.2.2 i
    rw [hstoredFrame j hja (hjs 12) (hjs 13)]
    exact (hsolvedFrame j (by rintro ⟨i,hi⟩; exact hjs i hi.symm)).trans (hclassFrame j hj)

theorem pipelineProgram_finite {K b : Nat} (l : TreeWordClasses.Layout K b) (loop : Fin 3 → Fin (K+1))
    (M : Machine) (t : Tree Nat) (e : Finset Nat) (sources : List (TreeWordCorrection.EditSource K))
    (acc : Fin (K+1)) : Finite (Control (pipelineProgram l loop M t e sources acc)) := by
  haveI : Finite (Control (loopProgram l loop t e sources)) := loopProgram_finite l loop t e sources
  letI : Fintype (Control (loopProgram l loop t e sources)) := Fintype.ofFinite _
  infer_instance

end QuartetApprox.TreeWordLocalCollection
