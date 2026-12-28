module
public import QuartetApprox.MachineWordStreamLoop
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat}

def WordBound (S : Nat) (r : RegisterFile K) : Prop := ∀ i,(r i).length≤S

theorem WordBound.update (S : Nat) (r : RegisterFile K) (h : WordBound S r)
    (i : Fin (K+1)) (word : List Bool) (hw : word.length≤S) : WordBound S (Function.update r i word) := by
  intro j
  by_cases hj : j=i
  · subst j
    simpa only [Function.update_self] using hw
  · simpa only [Function.update_of_ne hj] using h j

def rangeState {α : Type} (n : Nat) (next : Nat → α → α) (cursor : Nat) (initial : α) :=
  ((List.range n).take cursor).foldl (fun state i => next i state) initial

@[simp] theorem rangeState_zero {α : Type} (n : Nat) (next : Nat → α → α) (initial : α) :
    rangeState n next 0 initial=initial := by simp [rangeState]

theorem rangeState_step {α : Type} (n cursor : Nat) (next : Nat → α → α) (initial : α) (hc : cursor<n) :
    rangeState n next (cursor+1) initial=next cursor (rangeState n next cursor initial) := by
  have ht := List.take_succ_eq_append_getElem (l := List.range n) (i := cursor) (by simpa using hc)
  rw [List.getElem_range (by simpa using hc)] at ht
  unfold rangeState
  rw [ht]
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]

@[simp] theorem rangeState_end {α : Type} (n : Nat) (next : Nat → α → α) (initial : α) :
    rangeState n next n initial=(List.range n).foldl (fun state i => next i state) initial := by
  simp [rangeState]

def FoldInvariant {α : Type} (n S : Nat) (next : Nat → α → α) (initial : α)
    (Code : α → RegisterFile K → Prop) (reference : RegisterFile K) (whole : Finset (Fin (K+1)))
    (temp : Fin (K+1)) (cursor : Nat) (r : RegisterFile K) : Prop :=
  StreamFrame whole r reference ∧ WordBound S r ∧ Code (rangeState n next cursor initial) r ∧ r temp=[]

def FoldPost {α : Type} (n S : Nat) (next : Nat → α → α) (initial : α)
    (Code : α → RegisterFile K → Prop) (reference : RegisterFile K) (whole : Finset (Fin (K+1)))
    (index counter temp : Fin (K+1)) (r : RegisterFile K) : Prop :=
  StreamFrame whole r reference ∧ WordBound S r ∧
    Code ((List.range n).foldl (fun state i => next i state) initial) r ∧
    r index=List.replicate n true ∧ r counter=[] ∧ r temp=[]

/-- Framed fold of an arbitrary semantic state through the actual unary
range controller. Code stability concerns only private bookkeeping writes;
each semantic step still requires a proved concrete body execution. -/
theorem rangeFold_runs {Q α : Type} (P : WordProgram K Q) (slot : Fin 3 → Fin (K+1))
    (hi : Function.Injective slot) (index : Fin (K+1))
    (hindexBound : index≠slot 0) (hindexCounter : index≠slot 1) (hindexTemp : index≠slot 2)
    (writes : Finset (Fin (K+1))) (hboundMut : slot 0∉writes) (hindexMut : index∉writes)
    (hcounterMut : slot 1∉writes) (htempMut : slot 2∉writes)
    (n S T : Nat) (hnS : n≤S) (next : Nat → α → α) (initial : α)
    (Code : α → RegisterFile K → Prop)
    (hcodeUpdate : ∀ state r i word,(i=index ∨ i=slot 1 ∨ i=slot 2) →
      Code state r → Code state (Function.update r i word))
    (reference : RegisterFile K) (hn : reference (slot 0)=List.replicate n true)
    (hbound : WordBound S reference) (hcode : Code initial reference)
    (hbody : ∀ current : Nat,current<n → ∀ state r,
      StreamFrame (streamMutable writes slot index) r reference → WordBound S r → Code state r →
      r (slot 0)=List.replicate n true → r index=List.replicate current true → r (slot 2)=[] →
      P.Runs T r (fun final => StreamFrame writes final r ∧ WordBound S final ∧ Code (next current state) final)) :
    (rangeProgram P slot index).Runs (S*(T+15)+16) reference
      (FoldPost n S next initial Code reference (streamMutable writes slot index) index (slot 1) (slot 2)) := by
  let whole := streamMutable writes slot index
  let invariant := FoldInvariant n S next initial Code reference whole (slot 2)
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
    have hpCode : Code (rangeState n next current initial) popped :=
      hcodeUpdate _ _ _ _ (Or.inr (Or.inl rfl)) hI.2.2.1
    have hpN : popped (slot 0)=List.replicate n true := (hpFrame (slot 0) hboundWhole).trans hn
    have hpIndex : popped index=List.replicate current true := by
      simpa only [popped,Function.update_of_ne hindexCounter] using hindex
    have hpTemp : popped (slot 2)=[] := by
      simpa only [popped,Function.update_of_ne (hi.ne (show (2 : Fin 3)≠1 by decide))] using hI.2.2.2
    obtain ⟨final,he,hpost⟩ := hbody current hc (rangeState n next current initial) popped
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
      simpa only [rangeState_step n current next initial hc,out] using hp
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
      simpa only [rangeState_zero,rangeSetupRegisters,rangeSetupFrame] using hfourth
    · simp only [rangeSetupRegisters,rangeSetupFrame,Function.update_of_ne (hi.ne (show (2 : Fin 3)≠1 by decide)),Function.update_self]
  obtain ⟨final,hI,hindex,hcounter,he⟩ := rangeProgram_eval P slot hi index hindexBound hindexCounter hindexTemp
    n T invariant hstep reference hn hstart
  have hrun : (rangeProgram P slot index).Runs
      ((reference (slot 1)).length+(reference index).length+(reference (slot 2)).length+n*(T+12)+16) reference
      (FoldPost n S next initial Code reference whole index (slot 1) (slot 2)) := by
    refine ⟨⟨.second .halt,final⟩,he,hI.1,hI.2.1,?_,hindex,hcounter,hI.2.2.2⟩
    simpa only [rangeState_end] using hI.2.2.1
  apply hrun.mono
  have hcounter := hbound (slot 1)
  have hindex := hbound index
  have htemp := hbound (slot 2)
  have hprod := Nat.mul_le_mul_right (T+12) hnS
  nlinarith

end QuartetApprox.WordProgram
