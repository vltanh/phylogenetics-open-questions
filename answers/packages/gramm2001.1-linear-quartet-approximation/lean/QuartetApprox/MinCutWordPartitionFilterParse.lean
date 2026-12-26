module
public import QuartetApprox.MinCutWordPartitionFilterCheck
@[expose] public section
namespace QuartetApprox.MinCut.Word.PartitionFilter
open WordProgram

def requestRead : Fin 2 → Fin 21 := ![3,4]
def requestCopy : Fin 3 → Fin 21 := ![4,17,18]
def requestMove : Fin 2 → Fin 21 := ![17,5]
def requestDecode : Fin 5 → Fin 21 := ![5,6,7,8,9]
theorem requestRead_injective : Function.Injective requestRead := by decide
theorem requestCopy_injective : Function.Injective requestCopy := by decide
theorem requestMove_injective : Function.Injective requestMove := by decide
theorem requestDecode_injective : Function.Injective requestDecode := by decide

def parse := sequence (AugmentRead.program requestRead) (sequence (copyProgram requestCopy)
  (sequence (clearProgram (5 : Fin 21)) (sequence (addProgram requestMove) (CapacityDecode.program.mapRegisters requestDecode))))

theorem parse_runs (vs : List Nat) (q : Request Nat) (tail : List (Request Nat))
    (acc : List Bool) (S : Nat) (r : RegisterFile 20) (small : WordBound S r)
    (vertices : r 0=Capacity.verticesWord vs) (requests : r 3=Capacity.requestsWord (q::tail)) (dest : r 20=acc) :
    parse.Runs (60*(S+1)) r (Base vs q tail acc S) := by
  obtain ⟨r1,h1,p1⟩ := AugmentRead.read_runs requestRead requestRead_injective (TreeWordLocalInput.requestWord q)
    (Capacity.requestsWord tail) r S small (by simpa [requestRead,Capacity.requestsWord] using requests)
  let r2 := copyRegisters requestCopy r1.registers
  have h2 := copyProgram_eval requestCopy requestCopy_injective r1.registers
  have b2 : WordBound S r2 := AugmentMatrix.copy_bound requestCopy r1.registers S p1.2.2.2
  let r3 := Function.update r2 (5 : Fin 21) []
  have h3 := eval_clearProgram (5 : Fin 21) r2
  have b3 : WordBound S r3 := b2.update _ _ _ [] (by simp)
  have word : r3 17=(TreeWordLocalInput.requestWord q).reverse := by
    simpa [r3,r2,copyRegisters,requestCopy,requestRead] using p1.2.1
  let r4 := moveRegisters requestMove (TreeWordLocalInput.requestWord q).reverse [] r3
  have h4 := eval_move requestMove requestMove_injective (TreeWordLocalInput.requestWord q).reverse [] r3 word (by simp [r3,requestMove])
  have b4 : WordBound S r4 := (b3.update _ _ _ [] (by simp)).update _ _ _ _ (by
    have hw := b3 17; rw [word] at hw; simpa using hw)
  have dinput : r4 (requestDecode 0)=TreeWordLocalInput.requestWord q := by simp [r4,moveRegisters,requestMove,requestDecode]
  obtain ⟨last,h5,p5⟩ := CapacityDecode.program_runs_saved requestDecode requestDecode_injective q S r4 (fun i => b4 (requestDecode i)) dinput
  have preserved (j : Fin 21) (hj : j≠3) (hj4 : j≠4) (h517 : j.val<5 ∨ 9<j.val) (hj17 : j≠17) (hj18 : j≠18) :
      last.registers j=r j := by
    have decoder : last.registers j=r4 j := p5.2.2.2.2.2.2 j (by
      intro ⟨k,hk⟩; fin_cases k <;> simp [requestDecode] at hk <;> omega)
    rw [decoder]
    have j5 : j≠5 := by intro h; subst j; simp at h517
    simpa only [r4,moveRegisters,requestMove,Matrix.cons_val,r3,r2,Function.update_of_ne j5,
      Function.update_of_ne hj17,copyRegisters,requestCopy,Function.update_of_ne hj18] using
      p1.2.2.1 j hj hj4
  have outBase : Base vs q tail acc S last.registers := by
    refine ⟨(preserved 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans vertices,?_,?_,?_,
      (preserved 20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans dest,?_⟩
    · have decoder := p5.2.2.2.2.2.2 3 (by decide)
      simpa [decoder,r4,moveRegisters,requestMove,r3,r2,copyRegisters,requestCopy,requestRead] using p1.1
    · have decoder := p5.2.2.2.2.2.2 4 (by decide)
      simpa [decoder,r4,moveRegisters,requestMove,r3,r2,copyRegisters,requestCopy,requestRead] using p1.2.1
    · intro i
      fin_cases i
      · simpa [querySlot,endpoint,requestDecode] using p5.2.1
      · simpa [querySlot,endpoint,requestDecode] using p5.2.2.1
      · simpa [querySlot,endpoint,requestDecode] using p5.2.2.2.1
    · exact InitializeRepeat.framed_bound requestDecode r4 last.registers S b4
        p5.2.2.2.2.2.1 p5.2.2.2.2.2.2
  have hall := sequence_eval (AugmentRead.program requestRead) _ _ _ _ _ _ h1
    (sequence_eval (copyProgram requestCopy) _ _ _ _ _ _ h2
      (sequence_eval (clearProgram (5 : Fin 21)) _ _ _ _ _ _ h3
        (sequence_eval (addProgram requestMove) (CapacityDecode.program.mapRegisters requestDecode) _ _ _ _ _ h4 h5)))
  let budget := 5*(S+1)+((r1.registers 17).length+(r1.registers 18).length+7*(r1.registers 4).length+10+
    ((r2 5).length+2+(2*(TreeWordLocalInput.requestWord q).reverse.length+2+25*(S+1)+1)+1)+1)+1
  have whole : parse.Runs budget r (Base vs q tail acc S) := by
    refine ⟨last.mapState (fun q => .second (.second (.second (.second q)))),?_,outBase⟩
    simpa only [parse,budget,WordProgram.sequence,WordConfig.mapState,requestCopy,Matrix.cons_val,clearProgram] using hall
  apply whole.mono
  have a := p1.2.2.2 17
  have b := p1.2.2.2 18
  have c := p1.2.2.2 4
  have d : (r2 5).length≤S := b2 5
  have w := b3 17
  rw [word,List.length_reverse] at w
  dsimp only [budget]
  simp only [List.length_reverse]
  omega

end QuartetApprox.MinCut.Word.PartitionFilter
