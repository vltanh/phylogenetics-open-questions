module
public import QuartetApprox.MachineAnchorFinish
@[expose] public section
namespace QuartetApprox.AnchorInputMachine
open WordProgram

def normalizedTags (n a : Nat) (data : Profile) :=
  tagStream ((choose 3 (List.range (n-1))).map (normalizedAnchorData a data))

theorem normalizedTags_length_le_input (n a : Nat) (data : Profile) (ha : a<n) :
    (normalizedTags n a data).length≤(inputCode 4 n data).length := by
  unfold normalizedTags
  rw [← selectedAnchorValues_order n a ha data,tagStream_length]
  have hs : (selectedAnchorValues n a data).length≤(choose 4 (List.range n)).length :=
    List.length_filterMap_le _ _
  have hl := inputCode_length_tagStream 4 n data
  omega

/-- The full fixed finite preprocessing program produces exactly the
original normalized rooted inputCode from the original quartet inputCode.
The saved anchor and caller registers outside this20-register subroutine
remain available; its private size bound is restored for repeated calls. -/
theorem program_runs (n a : Nat) (data : Profile) (ha : a<n) (r : Registers)
    (hinput : r 0=inputCode 4 n data) (hanchor : r 2=List.replicate a true)
    (hsmall : Small n r) (hacc : (r 3).length≤n) :
    program.Runs (1000*((inputCode 4 n data).length+1)^5) r (fun final =>
      final 0=inputCode 3 (n-1) (normalizedAnchorData a data) ∧ final 2=r 2 ∧ Small n final ∧ final 3=[]) := by
  obtain ⟨first,hfirst,hs⟩ := setup_runs n data r hinput hsmall hacc
  have hsource : first.registers 0=tagStream (groupValues n (allGroups n data) 0++[]) := by
    simpa only [List.append_nil,allGroups_order] using hs.1
  have hfirstAnchor : first.registers 2=List.replicate a true := hs.2.2.1.trans hanchor
  obtain ⟨second,hsecond,hq⟩ := quadrupleLoops_runs n a data [] (by omega) first.registers
    hs.2.1 hfirstAnchor hsource hs.2.2.2.2
  have hsecond0 : second.registers 0=[] := by simpa using hq.2.2.1
  have hsecond1 : second.registers 1=List.replicate n true := (hq.1 1 (by decide)).trans hs.2.1
  have hsecond2 : second.registers 2=r 2 := (hq.1 2 (by decide)).trans hs.2.2.1
  have hsecond3 : second.registers 3=(normalizedTags n a data).reverse := by
    simpa only [allEmits_normalized n a data ha,hs.2.2.2.1,List.append_nil,normalizedTags] using hq.2.2.2.1
  obtain ⟨third,hthird,hf⟩ := finish_runs n (normalizedTags n a data) second.registers
    hsecond0 hsecond1 hsecond3 hq.2.1
  have hlast := sequence_eval quadrupleLoops finish _ _ second _ third hsecond hthird
  have hall := sequence_eval setup (sequence quadrupleLoops finish) _ _ first _ _ hfirst hlast
  let budget := 20*(n+1)+(600*(n+1)^5+(2*(normalizedTags n a data).length+11*n+22)+1)+1
  have hr : program.Runs budget r (fun final =>
      final 0=inputCode 3 (n-1) (normalizedAnchorData a data) ∧ final 2=r 2 ∧ Small n final ∧ final 3=[]) := by
    refine ⟨(third.mapState SequenceState.second).mapState SequenceState.second,?_,?_,?_,hf.2.2.2,hf.2.2.1⟩
    · simpa only [AnchorInputMachine.program,WordConfig.mapState,WordProgram.sequence,budget] using hall
    · simpa only [inputCode_tagStream,normalizedTags,WordConfig.mapState] using hf.1
    · simpa only [WordConfig.mapState] using hf.2.1.trans hsecond2
  apply hr.mono
  let L := (inputCode 4 n data).length
  have hn : n≤L := by
    have hl := inputCode_length_tagStream 4 n data
    dsimp only [L]
    omega
  have htags : (normalizedTags n a data).length≤L := normalizedTags_length_le_input n a data ha
  have hpow : (n+1)^5≤(L+1)^5 := by gcongr
  have hfour : 1≤(L+1)^4 := Nat.one_le_pow 4 (L+1) (by omega)
  have hlinearPower : L+1≤(L+1)^5 := by
    rw [pow_succ]
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (L+1) hfour
  have hrest : 20*(n+1)+2*(normalizedTags n a data).length+11*n+24≤50*(L+1) := by omega
  have hrestPower := hrest.trans (Nat.mul_le_mul_left 50 hlinearPower)
  have hloopPower := Nat.mul_le_mul_left 600 hpow
  change budget≤1000*(L+1)^5
  dsimp only [budget]
  omega

noncomputable def programFintype : Fintype (Control program) := by
  letI : Finite (Control program) := program_finite
  exact Fintype.ofFinite _

/-- Framed entry point for the complete anchoring wrapper. Only the20
fixed assigned registers participate; every outside caller word survives. -/
theorem program_runs_frame {K : Nat} (slot : Fin 20 → Fin (K+1)) (hi : Function.Injective slot)
    (n a : Nat) (data : Profile) (ha : a<n) (r : RegisterFile K)
    (hinput : r (slot 0)=inputCode 4 n data) (hanchor : r (slot 2)=List.replicate a true)
    (hsmall : ∀ i : Fin 20,i≠0 → i≠3 → (r (slot i)).length≤n) (hacc : (r (slot 3)).length≤n) :
    (program.mapRegisters slot).Runs (1000*((inputCode 4 n data).length+1)^5) r (fun final =>
      final (slot 0)=inputCode 3 (n-1) (normalizedAnchorData a data) ∧ final (slot 2)=r (slot 2) ∧
      (∀ i : Fin 20,i≠0 → i≠3 → (final (slot i)).length≤n) ∧ final (slot 3)=[] ∧
      ∀ j : Fin (K+1),(¬∃ i,slot i=j) → final j=r j) := by
  let small : Registers := fun i => r (slot i)
  obtain ⟨final,he,hpost⟩ := program_runs n a data ha small hinput hanchor hsmall hacc
  have hp := eval_mapRegisters program slot hi r (1000*((inputCode 4 n data).length+1)^5) ⟨program.start,small⟩
  rw [he,Option.map_some] at hp
  have hembed : Function.extend slot small r=r := extend_registerFile_self slot hi r
  refine ⟨final.mapRegisters slot r,?_,?_,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,hembed] using hp
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,small] using hpost.2.1
  · intro i h0 h3
    simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.1 i h0 h3
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.2
  · intro j hj
    exact Function.extend_apply' _ _ _ hj

end QuartetApprox.AnchorInputMachine
