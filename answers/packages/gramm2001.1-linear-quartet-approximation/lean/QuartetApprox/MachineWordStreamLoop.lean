module
public import QuartetApprox.MachineAnchorGroupsData
@[expose] public section
namespace QuartetApprox.WordProgram
open AnchorInputMachine (groupValues groupValues_step groupValues_end)
variable {K : Nat}

def StreamFrame (writes : Finset (Fin (K+1))) (r reference : RegisterFile K) : Prop :=
  ∀ i,i∉writes → r i=reference i

/-- All words except the input stream and accumulator obey the supplied
memory bound. The bound may exceed the number of loop iterations. -/
def StreamSmall (S : Nat) (src acc : Fin (K+1)) (r : RegisterFile K) : Prop :=
  ∀ i,i≠src → i≠acc → (r i).length≤S

theorem StreamSmall.update (S : Nat) (src acc : Fin (K+1)) (r : RegisterFile K)
    (h : StreamSmall S src acc r) (i : Fin (K+1)) (word : List Bool) (hw : word.length≤S) :
    StreamSmall S src acc (Function.update r i word) := by
  intro j hs ha
  by_cases hj : j=i
  · subst j
    simpa only [Function.update_self] using hw
  · simpa only [Function.update_of_ne hj] using h j hs ha

def streamMutable (writes : Finset (Fin (K+1))) (slot : Fin 3 → Fin (K+1)) (index : Fin (K+1)) :=
  insert index (insert (slot 1) (insert (slot 2) writes))

def streamAccum (n : Nat) (emits : Nat → List Bool) (cursor : Nat) (acc : List Bool) :=
  ((List.range n).take cursor).foldl (fun acc i => (emits i).reverse++acc) acc

@[simp] theorem streamAccum_zero (n : Nat) (emits : Nat → List Bool) (acc : List Bool) :
    streamAccum n emits 0 acc=acc := by simp [streamAccum]

theorem streamAccum_step (n cursor : Nat) (emits : Nat → List Bool) (acc : List Bool) (hc : cursor<n) :
    streamAccum n emits (cursor+1) acc=(emits cursor).reverse++streamAccum n emits cursor acc := by
  have ht := List.take_succ_eq_append_getElem (l := List.range n) (i := cursor) (by simpa using hc)
  rw [List.getElem_range (by simpa using hc)] at ht
  unfold streamAccum
  rw [ht]
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem foldl_reverse_emissions {α : Type} (xs : List α) (emits : α → List Bool) (acc : List Bool) :
    xs.foldl (fun acc i => (emits i).reverse++acc) acc=(xs.flatMap emits).reverse++acc := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih,List.flatMap_cons,List.reverse_append,List.append_assoc]

theorem streamAccum_end (n : Nat) (emits : Nat → List Bool) (acc : List Bool) :
    streamAccum n emits n acc=((List.range n).flatMap emits).reverse++acc := by
  unfold streamAccum
  rw [show (List.range n).take n=List.range n by simp]
  exact foldl_reverse_emissions (List.range n) emits acc

def StreamInvariant (n S : Nat) (src acc : Fin (K+1)) (groups : Nat → List (Fin 3))
    (emits : Nat → List Bool) (suffix : List (Fin 3)) (reference : RegisterFile K)
    (whole : Finset (Fin (K+1))) (temp : Fin (K+1)) (cursor : Nat) (r : RegisterFile K) : Prop :=
  StreamFrame whole r reference ∧ StreamSmall S src acc r ∧ r src=tagStream (groupValues n groups cursor++suffix) ∧
    r acc=streamAccum n emits cursor (reference acc) ∧ r temp=[]

def StreamPost (n S : Nat) (src acc : Fin (K+1)) (emits : Nat → List Bool) (suffix : List (Fin 3))
    (reference : RegisterFile K) (whole : Finset (Fin (K+1))) (index counter temp : Fin (K+1))
    (r : RegisterFile K) : Prop :=
  StreamFrame whole r reference ∧ StreamSmall S src acc r ∧ r src=tagStream suffix ∧
    r acc=((List.range n).flatMap emits).reverse++reference acc ∧
    r index=List.replicate n true ∧ r counter=[] ∧ r temp=[]

/-- Generic caller-register adapter for the actual range compiler. Groups
are literal Fin3 profile tags; arbitrary Bool emissions include unary score
increments. The premise proves actual executions of the concrete body P. -/
theorem streamLoop_runs {Q : Type} (P : WordProgram K Q) (src acc : Fin (K+1))
    (slot : Fin 3 → Fin (K+1)) (hi : Function.Injective slot) (index : Fin (K+1))
    (hindexBound : index≠slot 0) (hindexCounter : index≠slot 1) (hindexTemp : index≠slot 2)
    (hindexSrc : index≠src) (hindexAcc : index≠acc) (hcounterSrc : slot 1≠src) (hcounterAcc : slot 1≠acc)
    (htempSrc : slot 2≠src) (htempAcc : slot 2≠acc) (writes : Finset (Fin (K+1)))
    (hboundMut : slot 0∉writes) (hindexMut : index∉writes) (hcounterMut : slot 1∉writes) (htempMut : slot 2∉writes)
    (n S T : Nat) (hnS : n≤S) (groups : Nat → List (Fin 3)) (emits : Nat → List Bool)
    (suffix : List (Fin 3)) (reference : RegisterFile K)
    (hn : reference (slot 0)=List.replicate n true) (hsmall : StreamSmall S src acc reference)
    (hsource : reference src=tagStream (groupValues n groups 0++suffix))
    (hgroup : ∀ current : Nat,current<n → ∀ r : RegisterFile K,
      StreamFrame (streamMutable writes slot index) r reference → StreamSmall S src acc r →
      r (slot 0)=List.replicate n true → r index=List.replicate current true → ∀ tail : List (Fin 3),
      r src=tagStream (groups current++tail) →
      P.Runs T r (fun final => StreamFrame writes final r ∧ StreamSmall S src acc final ∧
        final src=tagStream tail ∧ final acc=(emits current).reverse++r acc)) :
    (rangeProgram P slot index).Runs (S*(T+15)+16) reference
      (StreamPost n S src acc emits suffix reference (streamMutable writes slot index) index (slot 1) (slot 2)) := by
  let whole := streamMutable writes slot index
  let invariant := StreamInvariant n S src acc groups emits suffix reference whole (slot 2)
  have hboundWhole : slot 0∉whole := by
    simp only [whole,streamMutable,Finset.mem_insert,not_or]
    exact ⟨Ne.symm hindexBound,hi.ne (by decide),hi.ne (by decide),hboundMut⟩
  have hbody : ∀ remaining current r,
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
    have hpSmall : StreamSmall S src acc popped := StreamSmall.update S src acc r hI.2.1 _ _ (by simp; omega)
    have hpN : popped (slot 0)=List.replicate n true := (hpFrame (slot 0) hboundWhole).trans hn
    have hpIndex : popped index=List.replicate current true := by
      simpa only [popped,Function.update_of_ne hindexCounter] using hindex
    have hpSource : popped src=tagStream (groups current++(groupValues n groups (current+1)++suffix)) := by
      have hs : popped src=tagStream (groupValues n groups current++suffix) := by
        simpa only [popped,Function.update_of_ne (Ne.symm hcounterSrc)] using hI.2.2.1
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
      have hh : i≠index ∧ i≠slot 1 ∧ i≠slot 2 ∧ i∉writes := by simpa only [whole,streamMutable,Finset.mem_insert,not_or] using hout
      exact (Function.update_of_ne hh.1 _ _).trans ((hpost.1 i hh.2.2.2).trans
        ((Function.update_of_ne hh.2.1 _ _).trans (hI.1 i hout)))
    · apply StreamSmall.update S src acc final.registers hpost.2.1
      simp only [List.length_cons,hfIndex,List.length_replicate]
      omega
    · simpa only [out,Function.update_of_ne (Ne.symm hindexSrc)] using hpost.2.2.1
    · have hh : final.registers acc=(emits current).reverse++streamAccum n emits current (reference acc) := by
        simpa only [popped,Function.update_of_ne (Ne.symm hcounterAcc),hI.2.2.2.1] using hpost.2.2.2
      have hp := hh.trans (streamAccum_step n current emits (reference acc) hc).symm
      simpa only [out,Function.update_of_ne (Ne.symm hindexAcc)] using hp
    · have hp : popped (slot 2)=[] := by
        simpa only [popped,Function.update_of_ne (hi.ne (show (2 : Fin 3)≠1 by decide))] using hI.2.2.2.2
      have hf := (hpost.1 (slot 2) htempMut).trans hp
      simpa only [out,Function.update_of_ne (Ne.symm hindexTemp)] using hf
  have hstart : invariant 0 (rangeSetupRegisters slot index n reference) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i hout
      have hh : i≠index ∧ i≠slot 1 ∧ i≠slot 2 ∧ i∉writes := by simpa only [whole,streamMutable,Finset.mem_insert,not_or] using hout
      simp only [rangeSetupRegisters,rangeSetupFrame,Function.update_of_ne hh.1,
        Function.update_of_ne hh.2.1,Function.update_of_ne hh.2.2.1]
    · exact StreamSmall.update S src acc _ (StreamSmall.update S src acc _ (StreamSmall.update S src acc _
        (StreamSmall.update S src acc reference hsmall (slot 1) [] (by simp)) index [] (by simp))
        (slot 2) [] (by simp)) (slot 1) (List.replicate n true) (by simpa using hnS)
    · simpa only [rangeSetupRegisters,rangeSetupFrame,Function.update_of_ne (Ne.symm hcounterSrc),
        Function.update_of_ne (Ne.symm hindexSrc),Function.update_of_ne (Ne.symm htempSrc)] using hsource
    · simp only [rangeSetupRegisters,rangeSetupFrame,Function.update_of_ne (Ne.symm hcounterAcc),
        Function.update_of_ne (Ne.symm hindexAcc),Function.update_of_ne (Ne.symm htempAcc),streamAccum_zero]
    · simp only [rangeSetupRegisters,rangeSetupFrame,Function.update_of_ne (hi.ne (show (2 : Fin 3)≠1 by decide)),Function.update_self]
  obtain ⟨final,hI,hindex,hcounter,he⟩ := rangeProgram_eval P slot hi index hindexBound hindexCounter hindexTemp
    n T invariant hbody reference hn hstart
  have hrun : (rangeProgram P slot index).Runs
      ((reference (slot 1)).length+(reference index).length+(reference (slot 2)).length+n*(T+12)+16) reference
      (StreamPost n S src acc emits suffix reference whole index (slot 1) (slot 2)) := by
    refine ⟨⟨.second .halt,final⟩,he,hI.1,hI.2.1,?_,?_,hindex,hcounter,hI.2.2.2.2⟩
    · simpa only [groupValues_end,List.nil_append] using hI.2.2.1
    · simpa only [streamAccum_end] using hI.2.2.2.1
  apply hrun.mono
  have hcounter := hsmall (slot 1) hcounterSrc hcounterAcc
  have hindex := hsmall index hindexSrc hindexAcc
  have htemp := hsmall (slot 2) htempSrc htempAcc
  have hprod := Nat.mul_le_mul_right (T+12) hnS
  nlinarith

end QuartetApprox.WordProgram
