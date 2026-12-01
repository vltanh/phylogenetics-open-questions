module
public import QuartetApprox.MachineWordRangeSetup
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat} {Q : Type}

def rangeProgram (P : WordProgram K Q) (slot : Fin 3 → Fin (K+1)) (index : Fin (K+1)) :=
  sequence (rangeSetup slot index) (rangeLoop P (slot 1) index)

/-- A complete reusable range loop, including clearing prior work and
copying the saved bound. Repeated calls and nested range loops are allowed. -/
theorem rangeProgram_eval (P : WordProgram K Q) (slot : Fin 3 → Fin (K+1))
    (hi : Function.Injective slot) (index : Fin (K+1))
    (hi0 : index≠slot 0) (hi1 : index≠slot 1) (hi2 : index≠slot 2)
    (n bodyClock : Nat) (invariant : Nat → RegisterFile K → Prop)
    (hbody : ∀ remaining current r,
      r (slot 1)=List.replicate (remaining+1) true →
      r index=List.replicate current true → current+(remaining+1)=n → invariant current r →
      ∃ final : WordConfig K Q,
        P.eval bodyClock ⟨P.start,Function.update r (slot 1) (List.replicate remaining true)⟩=some final ∧
        final.registers index=List.replicate current true ∧
        final.registers (slot 1)=List.replicate remaining true ∧
        invariant (current+1) (Function.update final.registers index (true::final.registers index)))
    (r : RegisterFile K) (hn : r (slot 0)=List.replicate n true)
    (hinv : invariant 0 (rangeSetupRegisters slot index n r)) :
    ∃ final : RegisterFile K,invariant n final ∧ final index=List.replicate n true ∧ final (slot 1)=[] ∧
      (rangeProgram P slot index).eval
        ((r (slot 1)).length+(r index).length+(r (slot 2)).length+n*(bodyClock+12)+16)
        ⟨(rangeProgram P slot index).start,r⟩=some ⟨.second .halt,final⟩ := by
  have hs := rangeSetup_eval slot hi index hi0 hi1 hi2 n r hn
  obtain ⟨final,hf,hindex,hcounter,he⟩ := rangeLoop_eval P (slot 1) index (Ne.symm hi1)
    n bodyClock invariant hbody (rangeSetupRegisters slot index n r)
    (rangeSetupRegisters_counter slot index n r)
    (rangeSetupRegisters_index slot index hi1 hi2 n r) hinv
  refine ⟨final,hf,hindex,hcounter,?_⟩
  have hseq := sequence_eval (rangeSetup slot index) (rangeLoop P (slot 1) index) _ _ _ _ _ hs he
  have hclock : ((r (slot 1)).length+(r index).length+(r (slot 2)).length+7*n+13)+
      (n*(bodyClock+5)+2)+1=
      (r (slot 1)).length+(r index).length+(r (slot 2)).length+n*(bodyClock+12)+16 := by ring
  simpa only [hclock,rangeProgram,WordConfig.mapState,sequence] using hseq

theorem rangeProgramClock_polynomial (privateSize n N C d : Nat)
    (hprivate : privateSize ≤ N) (hn : n ≤ N+1) :
    privateSize+n*(C*(N+1)^d+12)+16 ≤ (C+40)*(N+1)^(d+1) := by
  let x := N+1
  let p := x^d
  let y := p*x
  have hx : 1 ≤ x := by dsimp [x]; omega
  have hp : 1 ≤ p := Nat.one_le_pow d x (by omega)
  have hxy : x ≤ y := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right x hp
  have hsmall : privateSize+12*n+16 ≤ 40*y := by
    calc
      _ ≤ 40*x := by dsimp [x]; omega
      _ ≤ _ := Nat.mul_le_mul_left 40 hxy
  have hprod := Nat.mul_le_mul_right (C*p) hn
  change privateSize+n*(C*p+12)+16 ≤ (C+40)*x^(d+1)
  calc
    _ = n*(C*p)+(privateSize+12*n+16) := by ring
    _ ≤ x*(C*p)+40*y := Nat.add_le_add hprod hsmall
    _ = (C+40)*y := by dsimp [y]; ring
    _ = _ := by rw [show y=x^(d+1) by dsimp [y,p]; rw [pow_succ]]

end QuartetApprox.WordProgram
