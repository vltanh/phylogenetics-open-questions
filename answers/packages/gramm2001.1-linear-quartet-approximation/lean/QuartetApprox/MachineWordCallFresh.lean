module
public import QuartetApprox.MachineWordCall
public import QuartetApprox.MachineWordCompare
@[expose] public section
namespace QuartetApprox.MachineCall
open WordProgram

theorem clear_entry_eval (M : Machine) (r : RegisterFile 3) (future : Nat) :
    (program M).eval ((r 1).length+(r 2).length+(r 3).length+3+future) ⟨.clearLeft,r⟩=
      (program M).eval future ⟨.inputHead,initialRegisters (r 0)⟩ := by
  let r1 := Function.update r (1 : Fin 4) []
  let r2 := Function.update r1 (2 : Fin 4) []
  let r3 := Function.update r2 (3 : Fin 4) []
  have hleft := clear_eval (program M) .clearLeft .clearRight 1 rfl (r 1) r rfl
    ((r 2).length+1+((r 3).length+1+future))
  have hright : (program M).eval ((r 2).length+1+((r 3).length+1+future)) ⟨.clearRight,r1⟩=
      (program M).eval ((r 3).length+1+future) ⟨.clearTemp,r2⟩ := by
    have h := clear_eval (program M) .clearRight .clearTemp 2 rfl (r 2) r1
      (by simp [r1]) ((r 3).length+1+future)
    simpa only [r2] using h
  have htemp : (program M).eval ((r 3).length+1+future) ⟨.clearTemp,r2⟩=
      (program M).eval future ⟨.inputHead,r3⟩ := by
    have h := clear_eval (program M) .clearTemp .inputHead 3 rfl (r 3) r2
      (by simp [r2,r1]) future
    simpa only [r3] using h
  have hfinal : r3=initialRegisters (r 0) := by
    funext i
    fin_cases i <;> simp [r3,r2,r1,initialRegisters]
  have ht : (r 1).length+1+((r 2).length+1+((r 3).length+1+future))=
      (r 1).length+(r 2).length+(r 3).length+3+future := by omega
  rw [ht] at hleft
  exact hleft.trans (hright.trans (htemp.trans (by rw [hfinal])))

/-- A call also clears arbitrary prior work contents. Its added clock is
exactly the total number of old private bits; no fresh-register assumption
is needed for repeated calls inside a surrounding algorithm. -/
theorem eval_call_fresh (M : Machine) (input out : List Bool) (fuel : Nat)
    (hrun : QuartetApprox.executes M input out fuel) (r : RegisterFile 3) (hr : r 0=input) :
    (program M).eval ((r 1).length+(r 2).length+(r 3).length+200*(input.length+fuel+1))
        ⟨.clearLeft,r⟩=some ⟨.halt,initialRegisters out⟩ := by
  let B := 200*(input.length+fuel+1)
  have hb : 3≤B := by dsimp [B]; omega
  have he := eval_call M input out fuel hrun
  have hempty := clear_entry_eval M (initialRegisters input) (B-3)
  have hempty' : (program M).eval B ((program M).initialConfig input)=
      (program M).eval (B-3) ⟨.inputHead,initialRegisters input⟩ := by
    change (program M).eval B ⟨.clearLeft,initialRegisters input⟩=_
    simpa [initialRegisters,show 3+(B-3)=B by omega] using hempty
  have hhead : (program M).eval (B-3) ⟨.inputHead,initialRegisters input⟩=
      some ⟨.halt,initialRegisters out⟩ := hempty'.symm.trans he
  have hclear := clear_entry_eval M r (B-3)
  rw [hr,show (r 1).length+(r 2).length+(r 3).length+3+(B-3)=
    (r 1).length+(r 2).length+(r 3).length+B by omega] at hclear
  exact hclear.trans hhead

theorem eval_call_frame_fresh {K : Nat} (M : Machine) (slot : Fin 4 → Fin (K+1))
    (hi : Function.Injective slot) (input out : List Bool) (fuel : Nat)
    (hrun : QuartetApprox.executes M input out fuel) (r : RegisterFile K) (hr : r (slot 0)=input) :
    ((program M).mapRegisters slot).eval
        ((r (slot 1)).length+(r (slot 2)).length+(r (slot 3)).length+200*(input.length+fuel+1))
        ⟨.clearLeft,r⟩=
      some ((⟨.halt,initialRegisters out⟩ : WordConfig 3 (MachineCallState M)).mapRegisters slot r) := by
  let small : RegisterFile 3 := fun i => r (slot i)
  have he := eval_call_fresh M input out fuel hrun small hr
  have hp := eval_mapRegisters (program M) slot hi r
    ((r (slot 1)).length+(r (slot 2)).length+(r (slot 3)).length+200*(input.length+fuel+1)) ⟨.clearLeft,small⟩
  rw [he,Option.map_some] at hp
  have hembed : Function.extend slot small r=r := extend_registerFile_self slot hi r
  simpa only [WordConfig.mapRegisters,hembed] using hp

end QuartetApprox.MachineCall
