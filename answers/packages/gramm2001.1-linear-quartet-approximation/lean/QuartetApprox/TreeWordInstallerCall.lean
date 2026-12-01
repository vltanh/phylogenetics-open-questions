module
public import QuartetApprox.TreeWordInstall
public import QuartetApprox.TreeWordLocalBackend
@[expose] public section
namespace QuartetApprox.TreeWordInstallerCall
open WordProgram
set_option maxRecDepth 8000
set_option synthInstance.maxSize 30000

def result {b : Nat} (T : Tree Nat) (anchors : Fin b → Nat) (N : Finset Nat → Tree Nat) : Tree Nat :=
  install (fun e => substitute (fun x => .tip (optionDecode x)) (N e))
    (TreeWordTemplate.rename (TreeWordTemplate.anchorLabel anchors) T)
def Spec (b : Nat) (T : Tree Nat) (M : Machine) (C d : Nat) : Prop :=
  ∀ anchors : Fin b → Nat,∀ N : Finset Nat → Tree Nat,
    executes M (TreeWordInstall.wire T anchors N) (outputCode (result T anchors N))
      (C*((TreeWordInstall.wire T anchors N).length+1)^d)

theorem exists_machine (b : Nat) (T : Tree Nat) (valid : onLabels b T) :
    ∃ M : Machine,∃ C d : Nat,Spec b T M C d := TreeWordInstall.installer_machine b T valid

def packSlots {K : Nat} (slot : Fin 32 → Fin (K+1)) (anchors locals : Fin (K+1)) : Fin 5 → Fin (K+1) :=
  ![anchors,locals,slot 0,slot 12,slot 13]
def program {K : Nat} (M : Machine) (slot : Fin 32 → Fin (K+1)) (anchors locals : Fin (K+1)) :=
  sequence (TreeWordLocalPack.program.mapRegisters (packSlots slot anchors locals))
    (TreeWordOriginalCall.program M (TreeWordLocalBackend.callSlots slot))
def clock (C d S : Nat) := 40*(S+1)+TreeWordOriginalCall.clock C d S+1

theorem packSlots_injective {K : Nat} (slot : Fin 32 → Fin (K+1)) (hi : Function.Injective slot)
    (anchors locals : Fin (K+1)) (different : anchors≠locals)
    (outsideAnchors : ∀ i,anchors≠slot i) (outsideLocals : ∀ i,locals≠slot i) :
    Function.Injective (packSlots slot anchors locals) := by
  have h1 := Ne.symm different
  have ha0 := outsideAnchors 0
  have ha1 := outsideAnchors 12
  have ha2 := outsideAnchors 13
  have hl0 := outsideLocals 0
  have hl1 := outsideLocals 12
  have hl2 := outsideLocals 13
  have ha0' := Ne.symm ha0
  have ha1' := Ne.symm ha1
  have ha2' := Ne.symm ha2
  have hl0' := Ne.symm hl0
  have hl1' := Ne.symm hl1
  have hl2' := Ne.symm hl2
  have hw0 := hi.ne (show (0 : Fin 32)≠12 by decide)
  have hw1 := hi.ne (show (0 : Fin 32)≠13 by decide)
  have hw2 := hi.ne (show (12 : Fin 32)≠13 by decide)
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all [packSlots]

/-- Pack both genuine computed arrays and call the implemented original
installer transition table, retaining every saved caller word. -/
theorem runs_install {K b : Nat} (T : Tree Nat) (M : Machine) (C d : Nat) (installer : Spec b T M C d)
    (slot : Fin 32 → Fin (K+1)) (hi : Function.Injective slot)
    (anchorReg localReg : Fin (K+1)) (different : anchorReg≠localReg)
    (outsideAnchors : ∀ i,anchorReg≠slot i) (outsideLocals : ∀ i,localReg≠slot i)
    (anchors : Fin b → Nat) (N : Finset Nat → Tree Nat) (S : Nat) (r : RegisterFile K)
    (anchorWords : r anchorReg=encodeWords ((List.ofFn anchors).map TreeWordRelabel.unary))
    (localWords : r localReg=encodeWords ((edgeNames T).map
      (fun e => outputCode (N (e.image (TreeWordTemplate.anchorLabel anchors))))))
    (wireSize : (TreeWordInstall.wire T anchors N).length ≤ S)
    (outputSize : (outputCode (result T anchors N)).length ≤ S) (small : WordBound S r) :
    (program M slot anchorReg localReg).Runs (clock C d S) r (fun final =>
      final (slot 0)=outputCode (result T anchors N) ∧ WordBound S final ∧
      ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
  let packed := TreeWordLocalPack.framedResult (packSlots slot anchorReg localReg) r
  have he := TreeWordLocalPack.eval_pack_saved (packSlots slot anchorReg localReg)
    (packSlots_injective slot hi anchorReg localReg different outsideAnchors outsideLocals) r
  have packedInput : packed (slot 0)=TreeWordInstall.wire T anchors N := by
    simp only [packed,TreeWordLocalPack.framedResult,packSlots,Matrix.cons_val,Function.update_self]
    rw [anchorWords,localWords,TreeWordInstall.wire_eq]
  have packedBound : WordBound S packed := by
    change WordBound S (Function.update (Function.update (Function.update r (slot 12) []) (slot 13) []) (slot 0)
      (encodeWords [r anchorReg,r localReg]))
    exact WordBound.update S _ (WordBound.update S _ (WordBound.update S r small (slot 12) [] (by simp))
      (slot 13) [] (by simp)) (slot 0) _ (by
        simpa only [TreeWordInstall.wire_eq,← anchorWords,← localWords] using wireSize)
  have packBudget : (r (slot 0)).length+(r (slot 12)).length+(r (slot 13)).length+
      12*((r anchorReg).length+(r localReg).length)+38 ≤ 40*(S+1) := by
    have h0 := small (slot 0)
    have h1 := small (slot 12)
    have h2 := small (slot 13)
    have h3 := small anchorReg
    have h4 := small localReg
    omega
  have hp := (TreeWordLocalPack.program.mapRegisters (packSlots slot anchorReg localReg)).eval_add_fuel _
    (40*(S+1)-((r (slot 0)).length+(r (slot 12)).length+(r (slot 13)).length+
      12*((r anchorReg).length+(r localReg).length)+38)) _ _ he
  have he' : (TreeWordLocalPack.program.mapRegisters (packSlots slot anchorReg localReg)).eval (40*(S+1))
      ⟨(TreeWordLocalPack.program.mapRegisters (packSlots slot anchorReg localReg)).start,r⟩=
      some ⟨.second (.second (.second (.second .halt))),packed⟩ := by
    rw [show (TreeWordLocalPack.program.mapRegisters (packSlots slot anchorReg localReg)).start=TreeWordLocalPack.program.start from rfl]
    simpa only [Nat.add_sub_of_le packBudget,packed,packSlots,Matrix.cons_val] using hp
  obtain ⟨final,hcall,houtput,hempty,hsmall,hframe⟩ := TreeWordOriginalCall.runs_call M
    (TreeWordLocalBackend.callSlots slot) (TreeWordLocalBackend.callSlots_injective slot hi)
    (TreeWordInstall.wire T anchors N) (outputCode (result T anchors N)) C d S packed
      (installer anchors N) packedInput wireSize outputSize packedBound
  have hall := sequence_eval (TreeWordLocalPack.program.mapRegisters (packSlots slot anchorReg localReg))
    (TreeWordOriginalCall.program M (TreeWordLocalBackend.callSlots slot)) _ _ _ _ _ he' hcall
  refine ⟨_,hall,houtput,hsmall,?_⟩
  intro j hj
  have hout : ¬∃ i,TreeWordLocalBackend.callSlots slot i=j := by
    rintro ⟨i,hi⟩
    exact hj ⟨![0,12,13,14] i,hi⟩
  change final.registers j=r j
  rw [hframe j hout]
  have h0 : j≠slot 0 := by intro he; exact hj ⟨0,he.symm⟩
  have h12 : j≠slot 12 := by intro he; exact hj ⟨12,he.symm⟩
  have h13 : j≠slot 13 := by intro he; exact hj ⟨13,he.symm⟩
  simp only [packed,TreeWordLocalPack.framedResult,packSlots,Matrix.cons_val,
    Function.update_of_ne h0,Function.update_of_ne h12,Function.update_of_ne h13]

end QuartetApprox.TreeWordInstallerCall
