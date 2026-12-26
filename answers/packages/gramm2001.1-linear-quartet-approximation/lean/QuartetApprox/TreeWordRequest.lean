module
public import QuartetApprox.TreeWordPresence
@[expose] public section
namespace QuartetApprox.TreeWordRequest
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

def querySlots : Fin 15 → Fin 17 := fun i => ⟨i.val,by omega⟩
def copySlots : Fin 3 → Fin 17 := ![15,0,16]
theorem querySlots_injective : Function.Injective querySlots := by
  intro i j h
  have hv := congrArg (fun x : Fin 17 => x.val) h
  exact Fin.ext hv
theorem copySlots_injective : Function.Injective copySlots := by decide

def copyProgram := WordProgram.copyProgram copySlots
def queryProgram := TreeWordQuery.program.mapRegisters querySlots
def presenceProgram := TreeWordPresence.program (14 : Fin 17)
def afterCopy := sequence queryProgram presenceProgram
def program := sequence copyProgram afterCopy

def resultRegisters (r : RegisterFile 16) : RegisterFile 16 :=
  Function.update (Function.update (Function.update (Function.update (Function.update r 0 []) 12 []) 13 []) 14 []) 16 []

abbrev Control := SequenceState (SequenceState Bool (SequenceState Bool WordCopyState))
  (SequenceState TreeWordQueryState TreeWordPresenceState)

def resultState (k : Nat) : Control := .second (.second (TreeWordPresence.resultState k))

def clock (S : Nat) := 1040*(S+1)^3

theorem eval_request (t : Tree Nat) (unique : (labels t).Nodup) (S a b c : Nat)
    (r : RegisterFile 16) (input : r 15=outputCode t) (size : (outputCode t).length≤ S)
    (scratch : ∀ i : Fin 17,i=0 ∨ i=12 ∨ i=13 ∨ i=16 → (r i).length≤ S)
    (haS : a≤ S) (hbS : b≤ S) (hcS : c≤ S)
    (ha : r 1=unary a) (hb : r 2=unary b) (hc : r 3=unary c)
    (clean : ∀ i : Fin 17,4≤ i.val → i.val≤ 11 → r i=[]) (empty : r 14=[]) :
    program.eval (clock S) ⟨program.start,r⟩=
      some ⟨resultState (TreeWordQuery.witnessCount a b c t),resultRegisters r⟩ := by
  let r1 := copyRegisters copySlots r
  let k := TreeWordQuery.witnessCount a b c t
  have hcopy := copyProgram_eval copySlots copySlots_injective r
  have hquery := TreeWordQuery.eval_query_saved querySlots querySlots_injective t unique S a b c r1
    (by simpa [r1,copyRegisters,copySlots,querySlots,Function.update] using input) size
    (by simpa [r1,copyRegisters,copySlots,querySlots,Function.update] using scratch 12 (by simp))
    (by simpa [r1,copyRegisters,copySlots,querySlots,Function.update] using scratch 13 (by simp)) haS hbS hcS
    (by simpa [r1,copyRegisters,copySlots,querySlots,Function.update] using ha)
    (by simpa [r1,copyRegisters,copySlots,querySlots,Function.update] using hb)
    (by simpa [r1,copyRegisters,copySlots,querySlots,Function.update] using hc) (by
      intro i hi4 hi11
      have h0 : querySlots i≠0 := by intro h; have := congrArg Fin.val h; dsimp [querySlots] at this; omega
      have h16 : querySlots i≠16 := by intro h; have := congrArg Fin.val h; dsimp [querySlots] at this; omega
      simpa only [r1,copyRegisters,copySlots,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
        Function.update_of_ne h0,Function.update_of_ne h16] using clean (querySlots i) hi4 hi11)
  let r2 := TreeWordQuery.framedResult querySlots k r1
  have hcounter : r2 14=unary k := by
    simp [r2,TreeWordQuery.framedResult,querySlots,r1,copyRegisters,copySlots,Function.update,empty]
  have hpresence := TreeWordPresence.eval_presence (14 : Fin 17) k r2 hcounter
  have hafter := sequence_eval queryProgram presenceProgram _ _ _ _ _ hquery hpresence
  have hall := sequence_eval copyProgram afterCopy _ _ _ _ _ hcopy hafter
  have hfinal : Function.update r2 (14 : Fin 17) []=resultRegisters r := by
    funext j
    fin_cases j <;> simp [r2,TreeWordQuery.framedResult,querySlots,r1,copyRegisters,copySlots,resultRegisters,Function.update]
  have hclock : (r (copySlots 1)).length+(r (copySlots 2)).length+7*(r (copySlots 0)).length+10+
      (1002*(S+1)^3+(k+2)+1)+1≤clock S := by
    have h0 := scratch 0 (by simp)
    have h16 := scratch 16 (by simp)
    have hk := (TreeWordQuery.witnessCount_le_nodes a b c t).trans ((TreeWordQuery.nodeCount_le_code t).trans size)
    simp only [copySlots,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,input,clock]
    nlinarith [show (S+1)^3≥ S+1 by nlinarith [Nat.zero_le (S*S)]]
  have hstart : program.start=.first copyProgram.start := rfl
  have hactual : program.eval
      ((r (copySlots 1)).length+(r (copySlots 2)).length+7*(r (copySlots 0)).length+10+
        (1002*(S+1)^3+(k+2)+1)+1) ⟨program.start,r⟩=
      some ⟨resultState k,resultRegisters r⟩ := by
    rw [hstart]
    simpa only [program,copyProgram,WordConfig.mapState,hfinal,resultState] using hall
  have hpad := eval_add_fuel program _ (clock S-((r (copySlots 1)).length+(r (copySlots 2)).length+
      7*(r (copySlots 0)).length+10+(1002*(S+1)^3+(k+2)+1)+1))
    ⟨program.start,r⟩ ⟨resultState k,resultRegisters r⟩ hactual
  convert hpad using 1
  dsimp only [k] at hclock ⊢
  congr 1
  omega

def framedResult {K : Nat} (slot : Fin 17 → Fin (K+1)) (r : RegisterFile K) : RegisterFile K :=
  Function.update (Function.update (Function.update (Function.update (Function.update r
    (slot 0) []) (slot 12) []) (slot 13) []) (slot 14) []) (slot 16) []

theorem eval_request_saved {K : Nat} (slot : Fin 17 → Fin (K+1)) (hi : Function.Injective slot)
    (t : Tree Nat) (unique : (labels t).Nodup) (S a b c : Nat) (r : RegisterFile K)
    (input : r (slot 15)=outputCode t) (size : (outputCode t).length≤ S)
    (scratch : ∀ i : Fin 17,i=0 ∨ i=12 ∨ i=13 ∨ i=16 → (r (slot i)).length≤ S)
    (haS : a≤ S) (hbS : b≤ S) (hcS : c≤ S)
    (ha : r (slot 1)=unary a) (hb : r (slot 2)=unary b) (hc : r (slot 3)=unary c)
    (clean : ∀ i : Fin 17,4≤ i.val → i.val≤ 11 → r (slot i)=[]) (empty : r (slot 14)=[]) :
    (program.mapRegisters slot).eval (clock S) ⟨program.start,r⟩=
      some ⟨resultState (TreeWordQuery.witnessCount a b c t),framedResult slot r⟩ := by
  let small : RegisterFile 16 := fun i => r (slot i)
  have hembed : Function.extend slot small r=r := extend_registerFile_self slot hi r
  have hfinal : Function.extend slot (resultRegisters small) r=framedResult slot r := by
    unfold resultRegisters
    rw [← update_extend_registers slot hi,← update_extend_registers slot hi,
      ← update_extend_registers slot hi,← update_extend_registers slot hi,
      ← update_extend_registers slot hi,hembed]
    rfl
  have he := eval_request t unique S a b c small input size scratch haS hbS hcS ha hb hc clean empty
  have hh := eval_mapRegisters program slot hi r (clock S) ⟨program.start,small⟩
  rw [he] at hh
  simpa only [WordConfig.mapRegisters,hembed,hfinal,Option.map_some] using hh

end QuartetApprox.TreeWordRequest
