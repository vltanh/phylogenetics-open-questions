module
public import QuartetApprox.TreeWordClassesEmit
@[expose] public section
namespace QuartetApprox.TreeWordClasses
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 8000
set_option synthInstance.maxSize 30000

def anchorValue {b : Nat} (labels : Fin b → Nat) (e : Finset Nat) (x : Nat) : Fin 4 :=
  ⟨TreeWordCorrection.result x 3 (TreeWordClassData.anchorEdits labels e),by
    apply TreeWordCorrection.result_lt x 3 4 _ (by decide)
    intro edit he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    have hv := (TreeWordClassData.anchorClass e i.val).isLt
    omega⟩
def anchorProgram {K b : Nat} (l : Layout K b) (e : Finset Nat) :=
  sequence (TreeWordAnchorClass.program l.correction l.anchor l.one l.two e)
    (TreeWordFiniteDecode.program 3 l.location)
def anchorClock (b S : Nat) := (41*b+15)*(S+1)
def anchorDecoded {K b : Nat} (l : Layout K b) (e : Finset Nat) : Control (anchorProgram l e) → Fin 4
  | .second (.done value) => value
  | _ => 0

theorem eval_anchor {K b : Nat} (l : Layout K b) (h : WellFormed l) (e : Finset Nat)
    (labels : Fin b → Nat) (x S : Nat) (threeS : 3 ≤ S) (r : RegisterFile K)
    (small : WordBound S r) (query : r l.current=unary x)
    (saved : ∀ i,r (l.anchor i)=unary (labels i)) (h1 : r l.one=unary 1) (h2 : r l.two=unary 2) :
    ∃ final : RegisterFile K,(anchorProgram l e).eval (anchorClock b S) ⟨(anchorProgram l e).start,r⟩=
      some ⟨.second (.done (anchorValue labels e x)),final⟩ ∧
      WordBound S final ∧ Frame l final r ∧ final l.location=[] := by
  obtain ⟨first,hfirst,hloc,hquery,hframe,hsmall⟩ := TreeWordAnchorClass.runs_anchor l.correction l.anchor
    l.one l.two e (anchor_valid l h e) labels x S threeS r small query saved h1 h2
  have hd := TreeWordFiniteDecode.eval_decode 3 l.location (anchorValue labels e x) first.registers hloc
  have hdecodeBound : (anchorValue labels e x).val+2 ≤ S+2 := by
    have hv := (anchorValue labels e x).isLt
    omega
  have hp := (TreeWordFiniteDecode.program 3 l.location).eval_add_fuel _
    ((S+2)-((anchorValue labels e x).val+2)) _ _ hd
  have hd' : (TreeWordFiniteDecode.program 3 l.location).eval (S+2)
      ⟨(TreeWordFiniteDecode.program 3 l.location).start,first.registers⟩=
      some ⟨.done (anchorValue labels e x),Function.update first.registers l.location []⟩ := by
    simpa only [Nat.add_sub_of_le hdecodeBound] using hp
  have he := sequence_eval (TreeWordAnchorClass.program l.correction l.anchor l.one l.two e)
    (TreeWordFiniteDecode.program 3 l.location) _ _ _ _ _ hfirst hd'
  have ht : TreeWordAnchorClass.clock b S+(S+2)+1 ≤ anchorClock b S := by
    unfold TreeWordAnchorClass.clock anchorClock
    nlinarith
  have hpad := (anchorProgram l e).eval_add_fuel _
    (anchorClock b S-(TreeWordAnchorClass.clock b S+(S+2)+1)) _ _ he
  refine ⟨Function.update first.registers l.location [],?_,?_,?_,by simp⟩
  · rw [show (anchorProgram l e).start=.first (TreeWordAnchorClass.program l.correction l.anchor l.one l.two e).start from rfl]
    simpa only [Nat.add_sub_of_le ht,anchorProgram,WordConfig.mapState] using hpad
  · exact WordBound.update S first.registers hsmall l.location [] (by simp)
  · have hf := Frame.of_correction l first.registers r hframe
    intro i hi
    rw [Function.update_of_ne hi.2.1]
    exact hf i hi

theorem anchorValue_fresh {b : Nat} (labels : Fin b → Nat) (e : Finset Nat) (x : Nat)
    (fresh : ∀ i,x≠labels i) : anchorValue labels e x=3 := by
  apply Fin.ext
  exact TreeWordClassData.anchor_result_fresh labels e x fresh

theorem anchorValue_at {b : Nat} (labels : Fin b → Nat) (hi : Function.Injective labels)
    (e : Finset Nat) (i : Fin b) :
    (anchorValue labels e (labels i)).val=(TreeWordClassData.anchorClass e i.val).val :=
  TreeWordClassData.anchor_result_at labels hi e i

end QuartetApprox.TreeWordClasses
