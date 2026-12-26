module
public import QuartetApprox.MachineAnchorFourthData
@[expose] public section
namespace QuartetApprox.AnchorInputMachine
open WordProgram

def FourthFrame (r reference : Registers) : Prop :=
  ∀ i : Fin 20,i≠0 → i≠3 → i≠7 → i≠11 → i≠15 → i≠16 → i≠17 → i≠18 → r i=reference i

def FourthInvariant (n a x y z : Nat) (data : Profile) (suffix : List (Fin 3))
    (acc : List Bool) (reference : Registers) (cursor : Nat) (r : Registers) : Prop :=
  FourthFrame r reference ∧ r 0=tagStream (fourthValues n x y z data cursor++suffix) ∧
    r 3=fourthAccum n a x y z data cursor acc ∧ WorkBound n r ∧ r 15=[]

def FourthPost (n a x y z : Nat) (data : Profile) (suffix : List (Fin 3))
    (acc : List Bool) (reference : Registers) (r : Registers) : Prop :=
  FourthFrame r reference ∧ r 0=tagStream suffix ∧
    r 3=(tagStream (selectedFourthValues a x y z data (List.range n))).reverse++acc ∧
    WorkBound n r ∧ r 15=[] ∧ r 7=List.replicate n true ∧ r 11=[]

theorem fourthLoop_runs (n a x y z : Nat) (data : Profile) (suffix : List (Fin 3))
    (han : a≤n) (hxn : x≤n) (hyn : y≤n) (hzn : z≤n) (reference : Registers)
    (hn : reference 1=List.replicate n true) (ha : reference 2=List.replicate a true)
    (hx : reference 4=List.replicate x true) (hy : reference 5=List.replicate y true)
    (hz : reference 6=List.replicate z true)
    (hsource : reference 0=tagStream (fourthValues n x y z data 0++suffix))
    (hwork : WorkBound n reference)
    (hprivate : (reference 7).length≤n ∧ (reference 11).length≤n ∧ (reference 15).length≤n) :
    fourthLoop.Runs (300*(n+1)^2) reference
      (FourthPost n a x y z data suffix (reference 3) reference) := by
  let slot : Fin 3 → Fin 20 := ![1,11,15]
  let invariant := FourthInvariant n a x y z data suffix (reference 3) reference
  have hi : Function.Injective slot := by decide
  have hbody : ∀ remaining current r,
      r (slot 1)=List.replicate (remaining+1) true → r 7=List.replicate current true →
      current+(remaining+1)=n → invariant current r →
      ∃ final : WordConfig 19 (Control quadBody),
        quadBody.eval (200*(n+1)) ⟨quadBody.start,Function.update r (slot 1) (List.replicate remaining true)⟩=some final ∧
        final.registers 7=List.replicate current true ∧
        final.registers (slot 1)=List.replicate remaining true ∧
        invariant (current+1) (Function.update final.registers 7 (true::final.registers 7)) := by
    intro remaining current r hcounter hindex hcount hI
    have hc : current<n := by omega
    let popped := Function.update r (11 : Fin 20) (List.replicate remaining true)
    have hg : Good n popped popped := by
      refine ⟨by intro i _ _ _; rfl,?_⟩
      simpa [popped,WorkBound] using hI.2.2.2.1
    have hp2 : popped 2=List.replicate a true := by
      simpa [popped] using (hI.1 2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans ha
    have hp4 : popped 4=List.replicate x true := by
      simpa [popped] using (hI.1 4 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hx
    have hp5 : popped 5=List.replicate y true := by
      simpa [popped] using (hI.1 5 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hy
    have hp6 : popped 6=List.replicate z true := by
      simpa [popped] using (hI.1 6 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hz
    have hp7 : popped 7=List.replicate current true := by simpa [popped] using hindex
    have hp0 : popped 0=tagStream (fourthValues n x y z data current++suffix) := by
      simpa [popped] using hI.2.1
    have hp3 : popped 3=fourthAccum n a x y z data current (reference 3) := by
      simpa [popped] using hI.2.2.1
    let rest := tagStream (fourthValues n x y z data (current+1)++suffix)
    have hhead : StrictQuad x y z current → popped 0=tagBits (data [x,y,z,current])++rest := by
      intro hq
      exact hp0.trans (fourth_stream_head n x y z current data suffix hc hq)
    obtain ⟨final,he,hpost⟩ := quadBody_runs n a x y z current han hxn hyn hzn (by omega)
      popped popped hg hp2 hp4 hp5 hp6 hp7 (data [x,y,z,current]) rest hhead
    have hfinal7 : final.registers 7=List.replicate current true := by
      simpa [withIO] using (hpost.1 7 (by decide) (by decide) (by decide)).trans hp7
    have hfinal11 : final.registers 11=List.replicate remaining true := by
      simpa [withIO,popped] using hpost.1 11 (by decide) (by decide) (by decide)
    refine ⟨final,by simpa [slot,popped] using he,hfinal7,by simpa [slot] using hfinal11,?_⟩
    let out := Function.update final.registers (7 : Fin 20) (true::final.registers 7)
    change invariant (current+1) out
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i h0 h3 h7 h11 h15 h16 h17 h18
      have hf : final.registers i=r i := by
        simpa only [withIO,popped,Function.update_of_ne h3,Function.update_of_ne h0,
          Function.update_of_ne h11] using hpost.1 i h16 h17 h18
      exact (Function.update_of_ne h7 _ _).trans (hf.trans (hI.1 i h0 h3 h7 h11 h15 h16 h17 h18))
    · have hf : final.registers 0=
          if StrictQuad x y z current then rest else tagStream (fourthValues n x y z data current++suffix) := by
        simpa only [withIO,Function.update_of_ne (show (0 : Fin 20)≠3 by decide),Function.update_self,hp0]
          using hpost.1 0 (by decide) (by decide) (by decide)
      have hh := hf.trans (fourth_stream_next n x y z current data suffix hc)
      simpa only [out,Function.update_of_ne (show (0 : Fin 20)≠7 by decide)] using hh
    · have hf : final.registers 3=
          if StrictQuad x y z current then selectedAcc a x y z current (data [x,y,z,current])
            (fourthAccum n a x y z data current (reference 3))
          else fourthAccum n a x y z data current (reference 3) := by
        simpa only [withIO,Function.update_self,hp3] using hpost.1 3 (by decide) (by decide) (by decide)
      have hh := hf.trans (fourthAccum_step n a x y z current data (reference 3) hc).symm
      simpa only [out,Function.update_of_ne (show (3 : Fin 20)≠7 by decide)] using hh
    · simpa [out,WorkBound] using hpost.2
    · have hf : final.registers 15=[] := by
        simpa [withIO,popped,hI.2.2.2.2] using hpost.1 15 (by decide) (by decide) (by decide)
      simpa [out] using hf
  have hstart : invariant 0 (rangeSetupRegisters slot 7 n reference) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i h0 h3 h7 h11 h15 h16 h17 h18
      simp [rangeSetupRegisters,rangeSetupFrame,slot,Function.update,h7,h11,h15]
    · simpa [rangeSetupRegisters,rangeSetupFrame,slot] using hsource
    · simp [rangeSetupRegisters,rangeSetupFrame,slot]
    · simpa [rangeSetupRegisters,rangeSetupFrame,slot,WorkBound] using hwork
    · simp [rangeSetupRegisters,rangeSetupFrame,slot]
  obtain ⟨final,hI,hindex,hcounter,he⟩ := rangeProgram_eval quadBody slot hi 7
    (by decide) (by decide) (by decide) n (200*(n+1)) invariant hbody reference hn hstart
  have hrun : fourthLoop.Runs
      ((reference 11).length+(reference 7).length+(reference 15).length+n*(200*(n+1)+12)+16)
      reference (FourthPost n a x y z data suffix (reference 3) reference) := by
    refine ⟨⟨.second .halt,final⟩,?_,hI.1,?_,?_,hI.2.2.2.1,hI.2.2.2.2,?_,?_⟩
    · simpa [fourthLoop,slot] using he
    · simpa using hI.2.1
    · simpa only [fourthAccum_end] using hI.2.2.1
    · exact hindex
    · simpa [slot] using hcounter
  apply hrun.mono
  nlinarith [hprivate.1,hprivate.2.1,hprivate.2.2]

end QuartetApprox.AnchorInputMachine
