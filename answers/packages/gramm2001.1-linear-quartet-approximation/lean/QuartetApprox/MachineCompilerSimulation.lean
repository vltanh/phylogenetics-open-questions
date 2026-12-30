module
public import QuartetApprox.MachineCompilerFiles
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat} {Q : Type}

def tapeCfg (q : Q) (r : RegisterFile K) : FiniteControl.Cfg (TapeState K Q) :=
  ⟨.normal (.main q),[],(registerFileTape r).headD .blank,(registerFileTape r).tail⟩

theorem dispatch_push (P : WordProgram K Q) (q : Q) (r : RegisterFile K) (i : Fin (K+1))
    (b : Bool) (next : Q) (hc : P.code q=.push i b next) (fuel : Nat) :
    P.tapeControl.run (fuel+2) (tapeCfg q r)=
    P.tapeControl.run fuel ⟨.normal (.seekPush (beforeRegisters i) i b next),[],
      (registerFileTape r).headD .blank,(registerFileTape r).tail⟩ := by
  have ht : P.control.transition (.main q) ((registerFileTape r).headD .blank)=
      some (.seekPush (beforeRegisters i) i b next,(registerFileTape r).headD .blank,none) := by
    simp only [control,hc]
  exact P.control.lower_stay (.main q) _ [] _ _ _ fuel ht

theorem dispatch_pop (P : WordProgram K Q) (q : Q) (r : RegisterFile K) (i : Fin (K+1))
    (empty zero one : Q) (hc : P.code q=.pop i empty zero one) (fuel : Nat) :
    P.tapeControl.run (fuel+2) (tapeCfg q r)=
    P.tapeControl.run fuel ⟨.normal (.seekPop (beforeRegisters i) i empty zero one),[],
      (registerFileTape r).headD .blank,(registerFileTape r).tail⟩ := by
  have ht : P.control.transition (.main q) ((registerFileTape r).headD .blank)=
      some (.seekPop (beforeRegisters i) i empty zero one,(registerFileTape r).headD .blank,none) := by
    simp only [control,hc]
  exact P.control.lower_stay (.main q) _ [] _ _ _ fuel ht

theorem halt_run (P : WordProgram K Q) (q : Q) (r : RegisterFile K)
    (hc : P.code q=.halt) (fuel : Nat) :
    P.tapeControl.run (fuel+1) (tapeCfg q r)=some (r 0) := by
  have ht : P.control.transition (.main q) ((registerFileTape r).headD .blank)=none := by
    simp only [control,hc]
  have hh := P.control.lower_halt (.main q) [] ((registerFileTape r).headD .blank)
    (registerFileTape r).tail fuel ht
  simpa only [tapeControl,tapeCfg,bits_registerFile] using hh

/-- One word-register instruction has a real tape execution. Its finite
control is fixed; the cost is at most four times the current encoded file
length plus four, and all subsequent computations see the exact new file. -/
theorem step_run (P : WordProgram K Q) (c next : WordConfig K Q) (h : P.step c=some next) :
    ∃ cost : Nat, cost ≤ 4*(registerFileTape c.registers).length+4 ∧
      ∀ fuel : Nat,P.tapeControl.run (cost+fuel) (tapeCfg c.state c.registers)=
        P.tapeControl.run fuel (tapeCfg next.state next.registers) := by
  cases hc : P.code c.state with
  | halt => simp [step,hc] at h
  | push i b q =>
    simp only [step,hc,Option.some.injEq] at h
    subst next
    let cost := 2*(registerFileTape c.registers).length+4
    refine ⟨cost,by dsimp [cost]; omega,?_⟩
    intro fuel
    have hd := dispatch_push P c.state c.registers i b q hc
      (2*(registerFileTape c.registers).length+2+fuel)
    have hp := push_file P c.registers i b q fuel
    have ht : cost+fuel=(2*(registerFileTape c.registers).length+2+fuel)+2 := by dsimp [cost]; omega
    change P.tapeControl.run (cost+fuel) _=_
    rw [ht]
    exact hd.trans hp
  | pop i empty zero one =>
    cases hr : c.registers i with
    | nil =>
      simp only [step,hc,hr,Option.some.injEq] at h
      subst next
      let cost := 2*(registerTape (beforeWords c.registers i)).length+4
      have hb := pop_empty_cost_le c.registers i hr
      refine ⟨cost,by dsimp [cost]; omega,?_⟩
      intro fuel
      have hd := dispatch_pop P c.state c.registers i empty zero one hc
        (2*(registerTape (beforeWords c.registers i)).length+2+fuel)
      have hp := pop_empty_file P c.registers i empty zero one hr fuel
      have ht : cost+fuel=(2*(registerTape (beforeWords c.registers i)).length+2+fuel)+2 := by
        dsimp [cost]; omega
      change P.tapeControl.run (cost+fuel) _=_
      rw [ht]
      exact hd.trans hp
    | cons b word =>
      simp only [step,hc,hr,Option.some.injEq] at h
      subst next
      let cost := popCost c.registers i word+2
      have hb := popCost_le c.registers i b word hr
      refine ⟨cost,by dsimp [cost]; omega,?_⟩
      intro fuel
      have hd := dispatch_pop P c.state c.registers i empty zero one hc (popCost c.registers i word+fuel)
      have hp := pop_file P c.registers i empty zero one b word hr fuel
      have ht : cost+fuel=(popCost c.registers i word+fuel)+2 := by dsimp [cost]; omega
      change P.tapeControl.run (cost+fuel) _=_
      rw [ht]
      exact hd.trans hp

end QuartetApprox.WordProgram
