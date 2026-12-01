module
public import QuartetApprox.TreeWordClassesLoopInvariant
@[expose] public section
namespace QuartetApprox.TreeWordClasses
open WordProgram
open TreeWordRelabel (unary)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem loop_body {K b : Nat} (l : Layout K b) (h : WellFormed l)
    (slot : Fin 3 → Fin (K+1)) (g : LoopWellFormed l slot)
    (t : Tree Nat) (valid : onLabels b t) (e : Finset Nat) (he : e∈edgeNames t)
    (sources : List (TreeWordCorrection.EditSource K)) (safe : LoopSources l slot sources)
    (edits : List (Nat×Nat)) (bounded : ∀ edit∈edits,edit.2<(edgeNames t).length)
    (n S : Nat) (labels : Fin b → Nat) (ordered : StrictMono labels) (hn : ∀ i,labels i<n)
    (capacity : 5*n≤S) (threeS : 3≤S) (edgeS : (edgeNames t).length≤S) (data : Profile)
    (reference : RegisterFile K) (input : reference l.profile=inputCode 3 n data)
    (anchorWords : ∀ i,reference (l.anchor i)=unary (labels i))
    (one : reference l.one=unary 1) (two : reference l.two=unary 2)
    (editWords : TreeWordCorrection.SourceWords sources edits reference)
    (remaining current : Nat) (r : RegisterFile K)
    (counter : r (slot 1)=unary (remaining+1)) (index : r l.current=unary current)
    (total : current+(remaining+1)=n)
    (inv : LoopInvariant l slot (sourceClass n labels t data edits bounded e) n S reference current r) :
    ∃ final : WordConfig K (Control (leafProgram l t e sources)),
      (leafProgram l t e sources).eval (leafClock b t sources.length S)
        ⟨(leafProgram l t e sources).start,Function.update r (slot 1) (unary remaining)⟩=some final ∧
      final.registers l.current=unary current ∧ final.registers (slot 1)=unary remaining ∧
      LoopInvariant l slot (sourceClass n labels t data edits bounded e) n S reference (current+1)
        (Function.update final.registers l.current (true::final.registers l.current)) := by
  let first := Function.update r (slot 1) (unary remaining)
  have hnS : n≤S := by omega
  have hx : current<n := by omega
  have firstBound : WordBound S first := inv.1.update S r (slot 1) (unary remaining) (by simp only [unary,List.length_replicate]; omega)
  have firstFrame : LoopFrame l slot first reference := inv.2.2.1.update _ _ (fun _ hj => hj.2.2.2.1)
  have hp : first l.profile=inputCode 3 n data :=
    (firstFrame _ (loopProtected_core h g 0 (by decide) (by decide) (by decide) (by decide))).trans input
  have haw (i : Fin b) : first (l.anchor i)=unary (labels i) :=
    (firstFrame _ (loopProtected_anchor h g i)).trans (anchorWords i)
  have h1 : first l.one=unary 1 :=
    (firstFrame _ (loopProtected_core h g 4 (by decide) (by decide) (by decide) (by decide))).trans one
  have h2 : first l.two=unary 2 :=
    (firstFrame _ (loopProtected_core h g 5 (by decide) (by decide) (by decide) (by decide))).trans two
  have hedits := loopSourceWords_frame sources edits reference first safe editWords firstFrame
  have hxw : first l.current=unary current := by
    simpa only [first,Function.update_of_ne (g.current_ne 1)] using index
  have firstAcc : first l.acc=(classPrefix (sourceClass n labels t data edits bounded e) current).reverse := by
    simpa only [first,Function.update_of_ne (g.acc_ne 1)] using inv.2.1
  have space : (classBits (sourceClass n labels t data edits bounded e current)++first l.acc).length≤S := by
    have a := classBits_length (sourceClass n labels t data edits bounded e current)
    have p := classPrefix_length (sourceClass n labels t data edits bounded e) current
    rw [firstAcc,List.length_append,List.length_reverse]
    omega
  obtain ⟨last,exec,small,acc,frame⟩ := leaf_runs l h t valid e he sources (loopSources_protected safe)
    edits bounded n S current labels ordered hx hn hnS threeS edgeS data first hp hxw haw firstBound h1 h2 hedits space
  have savedIndex : last.registers l.current=unary current :=
    (frame _ (h.protected_core 1 (by decide) (by decide)) (h.core_ne 1 6 (by decide))).trans hxw
  have savedCounter : last.registers (slot 1)=unary remaining :=
    (frame _ (g.protected 1) ((g.outside_saved 1 (.inl 6)))).trans (Function.update_self _ _ _)
  refine ⟨last,exec,savedIndex,savedCounter,?_,?_,?_,?_⟩
  · exact small.update S last.registers l.current _ (by rw [savedIndex]; simp only [List.length_cons,unary,List.length_replicate]; omega)
  · rw [Function.update_of_ne (show l.acc≠l.current from h.core_ne 6 1 (by decide)),acc,firstAcc,classPrefix_reverse_succ]
  · exact (firstFrame.after_leaf frame).update _ _ (fun _ hj => hj.2.1)
  · omega

end QuartetApprox.TreeWordClasses
