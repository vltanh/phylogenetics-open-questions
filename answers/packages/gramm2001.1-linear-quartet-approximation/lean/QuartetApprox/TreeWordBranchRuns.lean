module
public import QuartetApprox.MachineWordRuns
public import QuartetApprox.MachineWordBranch
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat} {Q R : Type}

theorem runs_branch (A : WordProgram K Q) (B : Q → WordProgram K R)
    (first second : Nat) (r : RegisterFile K) (a : WordConfig K Q)
    (post : RegisterFile K → Prop) (hA : A.eval first ⟨A.start,r⟩=some a)
    (hB : (B a.state).Runs second a.registers post) :
    (branch A B).Runs (first+second+1) r post := by
  obtain ⟨b,hb,hpost⟩ := hB
  exact ⟨b.mapState (.second a.state),branch_eval A B first _ a second b hA hb,hpost⟩

theorem runs_choose_yes (A : WordProgram K Q) (B : WordProgram K R)
    (fuel : Nat) (r : RegisterFile K) (post : RegisterFile K → Prop)
    (he : A.Runs fuel r post) : (chooseProgram A B true).Runs fuel r post := by
  obtain ⟨final,he,hpost⟩ := he
  have hm := chooseProgram_eval_left A B true fuel ⟨A.start,r⟩
  rw [he,Option.map_some] at hm
  exact ⟨final.mapState .inl,by simpa only [chooseProgram,ite_true,WordConfig.mapState] using hm,hpost⟩

theorem runs_choose_no (A : WordProgram K Q) (B : WordProgram K R)
    (fuel : Nat) (r : RegisterFile K) (post : RegisterFile K → Prop)
    (he : B.Runs fuel r post) : (chooseProgram A B false).Runs fuel r post := by
  obtain ⟨final,he,hpost⟩ := he
  have hm := chooseProgram_eval_right A B false fuel ⟨B.start,r⟩
  rw [he,Option.map_some] at hm
  exact ⟨final.mapState .inr,by simpa only [chooseProgram,Bool.false_eq_true,ite_false,WordConfig.mapState] using hm,hpost⟩

end QuartetApprox.WordProgram
