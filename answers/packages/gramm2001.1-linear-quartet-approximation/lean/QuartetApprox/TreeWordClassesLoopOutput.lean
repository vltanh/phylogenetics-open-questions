module
public import QuartetApprox.TreeWordClassesLoopRun
public import QuartetApprox.MinCutWordArray
@[expose] public section
namespace QuartetApprox.TreeWordClasses
open WordProgram MinCut.Word
open TreeWordRelabel (unary)

def outputSlots {K b : Nat} (l : Layout K b) : Fin 2 → Fin (K+1) := ![l.acc,l.slot 15]
theorem outputSlots_injective {K b : Nat} {l : Layout K b} (h : WellFormed l) : Function.Injective (outputSlots l) := by
  intro i j he
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim ((h.core_outside 6 15) he)
  · exact False.elim ((h.core_outside 6 15) he.symm)
  · rfl

def loopProgram {K b : Nat} (l : Layout K b) (slot : Fin 3 → Fin (K+1)) (t : Tree Nat)
    (e : Finset Nat) (sources : List (TreeWordCorrection.EditSource K)) :=
  sequence (clearProgram l.acc) (sequence (rangeProgram l slot t e sources)
    (sequence (clearProgram (l.slot 15)) (addProgram (outputSlots l))))

def loopClock (b : Nat) (t : Tree Nat) (count n S : Nat) := rangeClock b t count n S+10*(S+1)

theorem classPrefix_source {b : Nat} (n : Nat) (labels : Fin b → Nat) (t : Tree Nat) (data : Profile)
    (edits : List (Nat×Nat)) (bounded : ∀ edit∈edits,edit.2<(edgeNames t).length) (e : Finset Nat) :
    classPrefix (sourceClass n labels t data edits bounded e) n=
      encodeWords (TreeWordClassAt.words (TreeWordRouteData.classes (TreeWordTemplate.rename (TreeWordTemplate.anchorLabel labels) t)
        (TreeWordClassData.extra n labels t) (TreeWordClassData.placement labels t (indexFunction labels t data edits bounded))
        (e.image (TreeWordTemplate.anchorLabel labels)) n)) := rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem loop_runs {K b : Nat} (l : Layout K b) (h : WellFormed l)
    (slot : Fin 3 → Fin (K+1)) (g : LoopWellFormed l slot)
    (t : Tree Nat) (valid : onLabels b t) (e : Finset Nat) (he : e∈edgeNames t)
    (sources : List (TreeWordCorrection.EditSource K)) (safe : LoopSources l slot sources)
    (edits : List (Nat×Nat)) (bounded : ∀ edit∈edits,edit.2<(edgeNames t).length)
    (n S : Nat) (labels : Fin b → Nat) (ordered : StrictMono labels) (hn : ∀ i,labels i<n)
    (capacity : 5*n≤S) (threeS : 3≤S) (edgeS : (edgeNames t).length≤S) (data : Profile)
    (r : RegisterFile K) (small : WordBound S r) (input : r l.profile=inputCode 3 n data)
    (anchorWords : ∀ i,r (l.anchor i)=unary (labels i)) (one : r l.one=unary 1) (two : r l.two=unary 2)
    (editWords : TreeWordCorrection.SourceWords sources edits r) (boundWord : r (slot 0)=unary n) :
    (loopProgram l slot t e sources).Runs (loopClock b t sources.length n S) r (fun out =>
      out (l.slot 15)=classPrefix (sourceClass n labels t data edits bounded e) n ∧ out l.acc=[] ∧
      WordBound S out ∧ LoopFrame l slot out r) := by
  let cleared := Function.update r l.acc []
  have he1 := eval_clearProgram l.acc r
  have clearBound := small.update S r l.acc [] (by simp)
  have clearFrame : LoopFrame l slot cleared r := (LoopFrame.refl l slot r).update _ _ (fun _ hj => hj.2.2.1)
  have clearedInput : cleared l.profile=inputCode 3 n data :=
    (clearFrame _ (loopProtected_core h g 0 (by decide) (by decide) (by decide) (by decide))).trans input
  have clearedAnchors (i : Fin b) : cleared (l.anchor i)=unary (labels i) :=
    (clearFrame _ (loopProtected_anchor h g i)).trans (anchorWords i)
  have clearedOne : cleared l.one=unary 1 :=
    (clearFrame _ (loopProtected_core h g 4 (by decide) (by decide) (by decide) (by decide))).trans one
  have clearedTwo : cleared l.two=unary 2 :=
    (clearFrame _ (loopProtected_core h g 5 (by decide) (by decide) (by decide) (by decide))).trans two
  have clearedEdits := loopSourceWords_frame sources edits r cleared safe editWords clearFrame
  have clearedBoundWord : cleared (slot 0)=unary n := by simpa only [cleared,Function.update_of_ne (show slot 0≠l.acc from g.outside_saved 0 (.inl 6))] using boundWord
  obtain ⟨middle,he2,mbound,macc,mframe,mindex,mcounter⟩ := range_runs l h slot g t valid e he sources safe edits bounded n S labels ordered hn capacity threeS edgeS data cleared clearBound clearedInput clearedAnchors clearedOne clearedTwo clearedEdits clearedBoundWord (Function.update_self _ _ _)
  let word := classPrefix (sourceClass n labels t data edits bounded e) n
  let ready := Function.update middle.registers (l.slot 15) []
  have he3 := eval_clearProgram (l.slot 15) middle.registers
  have readyBound := mbound.update S middle.registers (l.slot 15) [] (by simp)
  have source : ready (outputSlots l 0)=word.reverse := by
    simpa only [ready,outputSlots,Matrix.cons_val,Function.update_of_ne (show l.acc≠l.slot 15 from h.core_outside 6 15)] using macc
  have empty : ready (outputSlots l 1)=[] := by simp [ready,outputSlots]
  let out := moveRegisters (outputSlots l) word.reverse [] ready
  have he4 := eval_move (outputSlots l) (outputSlots_injective h) word.reverse [] ready source empty
  have h34 := sequence_eval (clearProgram (l.slot 15)) (addProgram (outputSlots l)) _ _ _ _ _ he3 he4
  have h234 := sequence_eval (rangeProgram l slot t e sources) (sequence (clearProgram (l.slot 15)) (addProgram (outputSlots l))) _ _ _ _ _ he2 h34
  have whole := sequence_eval (clearProgram l.acc) _ _ _ _ _ _ he1 h234
  have outValue : out (l.slot 15)=word := by simp [out,moveRegisters,outputSlots]
  have outEmpty : out l.acc=[] := by simp [out,moveRegisters,outputSlots,h.core_outside 6 15,Layout.acc]
  have outBound : WordBound S out := by
    dsimp only [out,moveRegisters]
    exact (readyBound.update S ready (outputSlots l 0) [] (by simp)).update S _ (outputSlots l 1) _
      (by simp only [List.length_append,List.length_reverse,List.length_nil,Nat.add_zero]; exact (classPrefix_length _ n).trans capacity)
  have frame : LoopFrame l slot out r := by
    intro j hj
    have ha := hj.2.2.1
    have ho := hj.1.2.2 15
    have hm : out j=middle.registers j := by
      simp only [out,moveRegisters,outputSlots,ready,Matrix.cons_val,Function.update_of_ne ha,Function.update_of_ne ho]
    exact hm.trans ((mframe j hj).trans (clearFrame j hj))
  have run : (loopProgram l slot t e sources).Runs
      ((r l.acc).length+2+(rangeClock b t sources.length n S+((middle.registers (l.slot 15)).length+2+(2*word.reverse.length+2)+1)+1)+1) r
      (fun out => out (l.slot 15)=word ∧ out l.acc=[] ∧ WordBound S out ∧ LoopFrame l slot out r) := by
    refine ⟨⟨.second (.second (.second .halt)),out⟩,?_,outValue,outEmpty,outBound,frame⟩
    simpa only [loopProgram,clearProgram,WordProgram.sequence,WordConfig.mapState,out] using whole
  have old := small l.acc
  have oldOut := mbound (l.slot 15)
  have len : word.length≤S := (classPrefix_length _ n).trans capacity
  exact run.mono (by unfold loopClock; simp only [List.length_reverse]; omega)

end QuartetApprox.TreeWordClasses
