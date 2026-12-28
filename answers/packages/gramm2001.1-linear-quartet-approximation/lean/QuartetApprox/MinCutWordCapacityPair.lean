module
public import QuartetApprox.MinCutWordCapacityGate
@[expose] public section
namespace QuartetApprox.MinCut.Word.CapacityPair
open WordProgram CapacityGate
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def program := sequence (ordered 6 7) (ordered 7 6)

/-- Both orientations are tested independently against the actual decoded
request endpoints. A matching test adds the actual unary request weight. -/
theorem program_runs (q : Request Nat) (S a b acc : Nat) (r : RegisterFile 15) (small : WordBound S r)
    (ha : r 0=List.replicate a true) (hb : r 1=List.replicate b true)
    (hfirst : r 6=List.replicate q.close₁ true) (hsecond : r 7=List.replicate q.close₂ true)
    (hw : r 9=List.replicate q.weight true) (hacc : r 3=List.replicate acc true)
    (size : acc+2*q.weight≤S) :
    program.Runs (170*(S+1)) r (Result S r (acc+Flow.singleCapacity q a b)) := by
  let forward := if a=q.close₁ ∧ b=q.close₂ then q.weight else 0
  let reverse := if a=q.close₂ ∧ b=q.close₁ then q.weight else 0
  obtain ⟨first,hfirstRun,hp⟩ := ordered_runs S a b q.close₁ q.close₂ q.weight acc 6 7
    (Or.inl rfl) (Or.inr rfl) r r (good_self S r small) ha hb hfirst hsecond hw hacc (by omega)
  let reference := setAcc r (acc+forward)
  have r0 : reference 0=List.replicate a true := by simpa [reference,setAcc] using ha
  have r1 : reference 1=List.replicate b true := by simpa [reference,setAcc] using hb
  have r6 : reference 6=List.replicate q.close₁ true := by simpa [reference,setAcc] using hfirst
  have r7 : reference 7=List.replicate q.close₂ true := by simpa [reference,setAcc] using hsecond
  have r9 : reference 9=List.replicate q.weight true := by simpa [reference,setAcc] using hw
  have r3 : reference 3=List.replicate (acc+forward) true := Function.update_self _ _ _
  have bound : acc+forward+q.weight≤S := by dsimp [forward]; split_ifs <;> omega
  obtain ⟨last,hlast,hq⟩ := ordered_runs S a b q.close₂ q.close₁ q.weight (acc+forward) 7 6
    (Or.inr rfl) (Or.inl rfl) reference first.registers hp r0 r1 r7 r6 r9 r3 bound
  have hall := sequence_eval (ordered 6 7) (ordered 7 6) _ _ _ _ _ hfirstRun hlast
  have sum : forward+reverse=Flow.singleCapacity q a b := by
    dsimp [forward,reverse,Flow.singleCapacity]
    split_ifs <;> omega
  have updated : setAcc reference ((acc+forward)+reverse)=setAcc r (acc+Flow.singleCapacity q a b) := by
    simp only [reference,setAcc,Function.update_idem,Nat.add_assoc,sum]
  have hr : program.Runs (80*(S+1)+80*(S+1)+1) r (Result S r (acc+Flow.singleCapacity q a b)) := by
    refine ⟨last.mapState .second,?_,?_⟩
    · simpa only [program,WordProgram.sequence,WordConfig.mapState] using hall
    · change Good S (setAcc r (acc+Flow.singleCapacity q a b)) last.registers
      simpa only [Result,updated,reverse] using hq
  exact hr.mono (by omega)

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.MinCut.Word.CapacityPair
