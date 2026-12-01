module
public import QuartetApprox.MachineWordRangeFold
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat}

def PrefixInvariant (S : Nat) (Code : Nat → RegisterFile K → Prop)
    (reference : RegisterFile K) (whole : Finset (Fin (K+1))) (temp : Fin (K+1))
    (cursor : Nat) (r : RegisterFile K) : Prop :=
  StreamFrame whole r reference ∧ WordBound S r ∧ Code cursor r ∧ r temp=[]

def PrefixPost (n S : Nat) (Code : Nat → RegisterFile K → Prop)
    (reference : RegisterFile K) (whole : Finset (Fin (K+1)))
    (index counter temp : Fin (K+1)) (r : RegisterFile K) : Prop :=
  StreamFrame whole r reference ∧ WordBound S r ∧ Code n r ∧
    r index=List.replicate n true ∧ r counter=[] ∧ r temp=[]

/-- A direct prefix invariant for the actual unary range controller. The
body is proved at the current cursor; bookkeeping writes preserve its code. -/
theorem rangePrefix_runs {Q : Type} (P : WordProgram K Q) (slot : Fin 3 → Fin (K+1))
    (hi : Function.Injective slot) (index : Fin (K+1))
    (hindexBound : index≠slot 0) (hindexCounter : index≠slot 1) (hindexTemp : index≠slot 2)
    (writes : Finset (Fin (K+1))) (hboundMut : slot 0∉writes) (hindexMut : index∉writes)
    (hcounterMut : slot 1∉writes) (htempMut : slot 2∉writes)
    (n S T : Nat) (hnS : n≤S) (Code : Nat → RegisterFile K → Prop)
    (hcodeUpdate : ∀ state r i word,(i=index ∨ i=slot 1 ∨ i=slot 2) →
      Code state r → Code state (Function.update r i word))
    (reference : RegisterFile K) (hn : reference (slot 0)=List.replicate n true)
    (hbound : WordBound S reference) (hcode : Code 0 reference)
    (hbody : ∀ current : Nat,current<n → ∀ r,
      StreamFrame (streamMutable writes slot index) r reference → WordBound S r → Code current r →
      r (slot 0)=List.replicate n true → r index=List.replicate current true → r (slot 2)=[] →
      P.Runs T r (fun final => StreamFrame writes final r ∧ WordBound S final ∧ Code (current+1) final)) :
    (rangeProgram P slot index).Runs (S*(T+15)+16) reference
      (PrefixPost n S Code reference (streamMutable writes slot index) index (slot 1) (slot 2)) := by
  let whole := streamMutable writes slot index
  let invariant := PrefixInvariant S Code reference whole (slot 2)
  have hboundWhole : slot 0∉whole := by
    simp only [whole,streamMutable,Finset.mem_insert,not_or]
    exact ⟨Ne.symm hindexBound,hi.ne (by decide),hi.ne (by decide),hboundMut⟩
  have hstep : ∀ remaining current r,
      r (slot 1)=List.replicate (remaining+1) true → r index=List.replicate current true →
      current+(remaining+1)=n → invariant current r →
      ∃ final : WordConfig K Q,
        P.eval T ⟨P.start,Function.update r (slot 1) (List.replicate remaining true)⟩=some final ∧
        final.registers index=List.replicate current true ∧ final.registers (slot 1)=List.replicate remaining true ∧
        invariant (current+1) (Function.update final.registers index (true::final.registers index)) := by
    intro remaining current r hcounter hindex hcount hI
    have hc : current<n := by omega
    let popped := Function.update r (slot 1) (List.replicate remaining true)
    have hpFrame : StreamFrame whole popped reference := by
      intro i hout
      have hh : i≠index ∧ i≠slot 1 ∧ i≠slot 2 ∧ i∉writes := by simpa only [whole,streamMutable,Finset.mem_insert,not_or] using hout
      exact (Function.update_of_ne hh.2.1 _ _).trans (hI.1 i hout)
    have hpBound : WordBound S popped := WordBound.update S r hI.2.1 _ _ (by simp; omega)
    have hpCode : Code current popped :=
      hcodeUpdate _ _ _ _ (Or.inr (Or.inl rfl)) hI.2.2.1
    have hpN : popped (slot 0)=List.replicate n true := (hpFrame (slot 0) hboundWhole).trans hn
    have hpIndex : popped index=List.replicate current true := by
      simpa only [popped,Function.update_of_ne hindexCounter] using hindex
    have hpTemp : popped (slot 2)=[] := by
      simpa only [popped,Function.update_of_ne (hi.ne (show (2 : Fin 3)≠1 by decide))] using hI.2.2.2
    obtain ⟨final,he,hpost⟩ := hbody current hc popped
      hpFrame hpBound hpCode hpN hpIndex hpTemp
    have hfIndex : final.registers index=List.replicate current true := (hpost.1 index hindexMut).trans hpIndex
    have hfCounter : final.registers (slot 1)=List.replicate remaining true := by
      simpa only [popped,Function.update_self] using hpost.1 (slot 1) hcounterMut
    refine ⟨final,he,hfIndex,hfCounter,?_⟩
    let out := Function.update final.registers index (true::final.registers index)
    change invariant (current+1) out
    refine ⟨?_,?_,?_,?_⟩
    · intro i hout
      have hh : i≠index ∧ i≠slot 1 ∧ i≠slot 2 ∧ i∉writes := by simpa only [whole,streamMutable,Finset.mem_insert,not_or] using hout
      exact (Function.update_of_ne hh.1 _ _).trans ((hpost.1 i hh.2.2.2).trans
        ((Function.update_of_ne hh.2.1 _ _).trans (hI.1 i hout)))
    · apply WordBound.update S final.registers hpost.2.1
      simp only [List.length_cons,hfIndex,List.length_replicate]
      omega
    · have hp := hcodeUpdate _ _ index (true::final.registers index) (Or.inl rfl) hpost.2.2
      exact hp
    · have hf := (hpost.1 (slot 2) htempMut).trans hpTemp
      simpa only [out,Function.update_of_ne (Ne.symm hindexTemp)] using hf
  have hstart : invariant 0 (rangeSetupRegisters slot index n reference) := by
    refine ⟨?_,?_,?_,?_⟩
    · intro i hout
      have hh : i≠index ∧ i≠slot 1 ∧ i≠slot 2 ∧ i∉writes := by simpa only [whole,streamMutable,Finset.mem_insert,not_or] using hout
      simp only [rangeSetupRegisters,rangeSetupFrame,Function.update_of_ne hh.1,
        Function.update_of_ne hh.2.1,Function.update_of_ne hh.2.2.1]
    · exact WordBound.update S _ (WordBound.update S _ (WordBound.update S _
        (WordBound.update S reference hbound (slot 1) [] (by simp)) index [] (by simp))
        (slot 2) [] (by simp)) (slot 1) (List.replicate n true) (by simpa using hnS)
    · have hfirst := hcodeUpdate _ _ (slot 1) [] (Or.inr (Or.inl rfl)) hcode
      have hsecond := hcodeUpdate _ _ index [] (Or.inl rfl) hfirst
      have hthird := hcodeUpdate _ _ (slot 2) [] (Or.inr (Or.inr rfl)) hsecond
      have hfourth := hcodeUpdate _ _ (slot 1) (List.replicate n true) (Or.inr (Or.inl rfl)) hthird
      simpa only [rangeSetupRegisters,rangeSetupFrame] using hfourth
    · simp only [rangeSetupRegisters,rangeSetupFrame,Function.update_of_ne (hi.ne (show (2 : Fin 3)≠1 by decide)),Function.update_self]
  obtain ⟨final,hI,hindex,hcounter,he⟩ := rangeProgram_eval P slot hi index hindexBound hindexCounter hindexTemp
    n T invariant hstep reference hn hstart
  have hrun : (rangeProgram P slot index).Runs
      ((reference (slot 1)).length+(reference index).length+(reference (slot 2)).length+n*(T+12)+16) reference
      (PrefixPost n S Code reference whole index (slot 1) (slot 2)) := by
    refine ⟨⟨.second .halt,final⟩,he,hI.1,hI.2.1,?_,hindex,hcounter,hI.2.2.2⟩
    exact hI.2.2.1
  apply hrun.mono
  have hcounter := hbound (slot 1)
  have hindex := hbound index
  have htemp := hbound (slot 2)
  have hprod := Nat.mul_le_mul_right (T+12) hnS
  nlinarith

end QuartetApprox.WordProgram
