module
public import QuartetApprox.MachineAnchorGroupsData
@[expose] public section
namespace QuartetApprox.AnchorInputMachine
open WordProgram

def MutableFrame (writes : Finset (Fin 20)) (r reference : Registers) : Prop :=
  ∀ i : Fin 20,i∉writes → r i=reference i

def Small (n : Nat) (r : Registers) : Prop := ∀ i : Fin 20,i≠0 → i≠3 → (r i).length≤n

theorem Small.update (n : Nat) (r : Registers) (h : Small n r) (i : Fin 20) (word : List Bool)
    (hw : word.length≤n) : Small n (Function.update r i word) := by
  intro j h0 h3
  by_cases hj : j=i
  · subst j
    simpa only [Function.update_self] using hw
  · simpa only [Function.update_of_ne hj] using h j h0 h3

def groupMutable (writes : Finset (Fin 20)) (slot : Fin 3 → Fin 20) (index : Fin 20) :=
  insert index (insert (slot 1) (insert (slot 2) writes))

def GroupInvariant (n : Nat) (groups emits : Nat → List (Fin 3)) (suffix : List (Fin 3))
    (reference : Registers) (whole : Finset (Fin 20)) (temp : Fin 20) (cursor : Nat) (r : Registers) : Prop :=
  MutableFrame whole r reference ∧ Small n r ∧ r 0=tagStream (groupValues n groups cursor++suffix) ∧
    r 3=groupAccum n emits cursor (reference 3) ∧ r temp=[]

def GroupPost (n : Nat) (emits : Nat → List (Fin 3)) (suffix : List (Fin 3)) (reference : Registers)
    (whole : Finset (Fin 20)) (index counter temp : Fin 20) (r : Registers) : Prop :=
  MutableFrame whole r reference ∧ Small n r ∧ r 0=tagStream suffix ∧
    r 3=(tagStream ((List.range n).flatMap emits)).reverse++reference 3 ∧
    r index=List.replicate n true ∧ r counter=[] ∧ r temp=[]

/-- Compose genuine stream-processing body executions through the concrete
resettable range machine. The premise explicitly supplies actual evaluator
executions of P; no stream operation is installed as a machine instruction. -/
theorem groupLoop_runs {Q : Type} (P : WordProgram 19 Q) (slot : Fin 3 → Fin 20)
    (hi : Function.Injective slot) (hslot : slot 0=1) (index : Fin 20)
    (hindexBound : index≠slot 0) (hindexCounter : index≠slot 1) (hindexTemp : index≠slot 2)
    (hindex0 : index≠0) (hindex3 : index≠3) (hcounter0 : slot 1≠0) (hcounter3 : slot 1≠3)
    (htemp0 : slot 2≠0) (htemp3 : slot 2≠3) (writes : Finset (Fin 20))
    (h1Mut : (1 : Fin 20)∉writes) (hindexMut : index∉writes) (hcounterMut : slot 1∉writes) (htempMut : slot 2∉writes)
    (n T : Nat) (groups emits : Nat → List (Fin 3)) (suffix : List (Fin 3)) (reference : Registers)
    (hn : reference 1=List.replicate n true) (hsmall : Small n reference)
    (hsource : reference 0=tagStream (groupValues n groups 0++suffix))
    (hgroup : ∀ current : Nat,current<n → ∀ r : Registers,
      MutableFrame (groupMutable writes slot index) r reference → Small n r →
      r 1=List.replicate n true → r index=List.replicate current true → ∀ tail : List (Fin 3),
      r 0=tagStream (groups current++tail) →
      P.Runs T r (fun final => MutableFrame writes final r ∧ Small n final ∧ final 0=tagStream tail ∧
        final 3=(tagStream (emits current)).reverse++r 3)) :
    (rangeProgram P slot index).Runs (n*(T+15)+16) reference
      (GroupPost n emits suffix reference (groupMutable writes slot index) index (slot 1) (slot 2)) := by
  let whole := groupMutable writes slot index
  let invariant := GroupInvariant n groups emits suffix reference whole (slot 2)
  have h1index : (1 : Fin 20)≠index := by
    intro h
    exact hindexBound (h.symm.trans hslot.symm)
  have h1counter : (1 : Fin 20)≠slot 1 := by simpa only [hslot] using hi.ne (show (0 : Fin 3)≠1 by decide)
  have h1temp : (1 : Fin 20)≠slot 2 := by simpa only [hslot] using hi.ne (show (0 : Fin 3)≠2 by decide)
  have h1whole : (1 : Fin 20)∉whole := by simp only [whole,groupMutable,Finset.mem_insert,not_or]; exact ⟨h1index,h1counter,h1temp,h1Mut⟩
  have hbody : ∀ remaining current r,
      r (slot 1)=List.replicate (remaining+1) true → r index=List.replicate current true →
      current+(remaining+1)=n → invariant current r →
      ∃ final : WordConfig 19 Q,
        P.eval T ⟨P.start,Function.update r (slot 1) (List.replicate remaining true)⟩=some final ∧
        final.registers index=List.replicate current true ∧ final.registers (slot 1)=List.replicate remaining true ∧
        invariant (current+1) (Function.update final.registers index (true::final.registers index)) := by
    intro remaining current r hcounter hindex hcount hI
    have hc : current<n := by omega
    let popped := Function.update r (slot 1) (List.replicate remaining true)
    have hpFrame : MutableFrame whole popped reference := by
      intro i hout
      have hh : i≠index ∧ i≠slot 1 ∧ i≠slot 2 ∧ i∉writes := by simpa only [whole,groupMutable,Finset.mem_insert,not_or] using hout
      exact (Function.update_of_ne hh.2.1 _ _).trans (hI.1 i hout)
    have hpSmall : Small n popped := Small.update n r hI.2.1 _ _ (by simp; omega)
    have hpN : popped 1=List.replicate n true := (hpFrame 1 h1whole).trans hn
    have hpIndex : popped index=List.replicate current true := by
      simpa only [popped,Function.update_of_ne hindexCounter] using hindex
    have hpSource : popped 0=tagStream (groups current++(groupValues n groups (current+1)++suffix)) := by
      have hs : popped 0=tagStream (groupValues n groups current++suffix) := by
        simpa only [popped,Function.update_of_ne (Ne.symm hcounter0)] using hI.2.2.1
      rw [groupValues_step n current groups hc] at hs
      simpa only [List.append_assoc] using hs
    obtain ⟨final,he,hpost⟩ := hgroup current hc popped hpFrame hpSmall hpN hpIndex
      (groupValues n groups (current+1)++suffix) hpSource
    have hfIndex : final.registers index=List.replicate current true := (hpost.1 index hindexMut).trans hpIndex
    have hfCounter : final.registers (slot 1)=List.replicate remaining true := by
      simpa only [popped,Function.update_self] using hpost.1 (slot 1) hcounterMut
    refine ⟨final,he,hfIndex,hfCounter,?_⟩
    let out := Function.update final.registers index (true::final.registers index)
    change invariant (current+1) out
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i hout
      have hh : i≠index ∧ i≠slot 1 ∧ i≠slot 2 ∧ i∉writes := by simpa only [whole,groupMutable,Finset.mem_insert,not_or] using hout
      exact (Function.update_of_ne hh.1 _ _).trans ((hpost.1 i hh.2.2.2).trans
        ((Function.update_of_ne hh.2.1 _ _).trans (hI.1 i hout)))
    · apply Small.update n final.registers hpost.2.1
      simp only [List.length_cons,hfIndex,List.length_replicate]
      omega
    · simpa only [out,Function.update_of_ne (Ne.symm hindex0)] using hpost.2.2.1
    · have hh : final.registers 3=(tagStream (emits current)).reverse++groupAccum n emits current (reference 3) := by
        simpa only [popped,Function.update_of_ne (Ne.symm hcounter3),hI.2.2.2.1] using hpost.2.2.2
      have hp := hh.trans (groupAccum_step n current emits (reference 3) hc).symm
      simpa only [out,Function.update_of_ne (Ne.symm hindex3)] using hp
    · have hp : popped (slot 2)=[] := by
        simpa only [popped,Function.update_of_ne (hi.ne (show (2 : Fin 3)≠1 by decide))] using hI.2.2.2.2
      have hf := (hpost.1 (slot 2) htempMut).trans hp
      simpa only [out,Function.update_of_ne (Ne.symm hindexTemp)] using hf
  have hstart : invariant 0 (rangeSetupRegisters slot index n reference) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i hout
      have hh : i≠index ∧ i≠slot 1 ∧ i≠slot 2 ∧ i∉writes := by simpa only [whole,groupMutable,Finset.mem_insert,not_or] using hout
      simp only [rangeSetupRegisters,rangeSetupFrame,Function.update_of_ne hh.1,
        Function.update_of_ne hh.2.1,Function.update_of_ne hh.2.2.1]
    · exact Small.update n _ (Small.update n _ (Small.update n _ (Small.update n reference hsmall
        (slot 1) [] (by simp)) index [] (by simp)) (slot 2) [] (by simp)) (slot 1) (List.replicate n true) (by simp)
    · simpa only [rangeSetupRegisters,rangeSetupFrame,Function.update_of_ne (Ne.symm hcounter0),
        Function.update_of_ne (Ne.symm hindex0),Function.update_of_ne (Ne.symm htemp0)] using hsource
    · simp only [rangeSetupRegisters,rangeSetupFrame,Function.update_of_ne (Ne.symm hcounter3),
        Function.update_of_ne (Ne.symm hindex3),Function.update_of_ne (Ne.symm htemp3),groupAccum_zero]
    · simp only [rangeSetupRegisters,rangeSetupFrame,Function.update_of_ne (hi.ne (show (2 : Fin 3)≠1 by decide)),Function.update_self]
  obtain ⟨final,hI,hindex,hcounter,he⟩ := rangeProgram_eval P slot hi index hindexBound hindexCounter hindexTemp
    n T invariant hbody reference (by simpa only [hslot] using hn) hstart
  have hrun : (rangeProgram P slot index).Runs
      ((reference (slot 1)).length+(reference index).length+(reference (slot 2)).length+n*(T+12)+16) reference
      (GroupPost n emits suffix reference whole index (slot 1) (slot 2)) := by
    refine ⟨⟨.second .halt,final⟩,he,hI.1,hI.2.1,?_,?_,hindex,hcounter,hI.2.2.2.2⟩
    · simpa only [groupValues_end,List.nil_append] using hI.2.2.1
    · simpa only [groupAccum_end] using hI.2.2.2.1
  apply hrun.mono
  have hcounter := hsmall (slot 1) hcounter0 hcounter3
  have hindex := hsmall index hindex0 hindex3
  have htemp := hsmall (slot 2) htemp0 htemp3
  nlinarith

end QuartetApprox.AnchorInputMachine
