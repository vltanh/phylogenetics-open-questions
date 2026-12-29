module
public import QuartetApprox.MachineAnchorBodyDefs
@[expose] public section
namespace QuartetApprox.AnchorInputMachine
open WordProgram

def CoreEq (r reference : Registers) : Prop :=
  ∀ i : Fin 20,i≠16 → i≠17 → i≠18 → r i=reference i

def WorkBound (n : Nat) (r : Registers) : Prop :=
  (r 16).length≤n ∧ (r 17).length≤n ∧ (r 18).length≤n

def Good (n : Nat) (reference r : Registers) : Prop := CoreEq r reference ∧ WorkBound n r

def withIO (r : Registers) (source acc : List Bool) : Registers :=
  Function.update (Function.update r 0 source) 3 acc

def Result (n : Nat) (reference : Registers) (source acc : List Bool) (r : Registers) : Prop :=
  Good n (withIO reference source acc) r

theorem comparison_good (n a b : Nat) (i j : Fin 20) (reference r : Registers)
    (h : Good n reference r) (ha : a≤n) (hb : b≤n) :
    Good n reference (UnaryCompare.compareRegisters (comparisonSlots i j) a b r) := by
  constructor
  · intro k h16 h17 h18
    rw [UnaryCompare.compareRegisters_frame (comparisonSlots i j) a b r k
      (by simpa [comparisonSlots] using h16) (by simpa [comparisonSlots] using h17)
      (by simpa [comparisonSlots] using h18)]
    exact h.1 k h16 h17 h18
  · constructor
    · simp [UnaryCompare.compareRegisters,comparisonSlots,WorkBound]
      omega
    · constructor
      · simp [UnaryCompare.compareRegisters,comparisonSlots,WorkBound]
        omega
      · simp [UnaryCompare.compareRegisters,comparisonSlots,WorkBound]

theorem withIO_good (n : Nat) (reference r : Registers) (source acc : List Bool)
    (h : Good n reference r) : Good n (withIO reference source acc) (withIO r source acc) := by
  constructor
  · intro i h16 h17 h18
    by_cases hi0 : i=0
    · subst i
      simp [withIO]
    · by_cases hi3 : i=3
      · subst i
        simp [withIO]
      · simpa only [withIO,Function.update_of_ne hi0,Function.update_of_ne hi3]
          using h.1 i h16 h17 h18
  · simpa only [WorkBound,withIO,Function.update_of_ne (show (16 : Fin 20)≠3 by decide),
      Function.update_of_ne (show (16 : Fin 20)≠0 by decide),
      Function.update_of_ne (show (17 : Fin 20)≠3 by decide),
      Function.update_of_ne (show (17 : Fin 20)≠0 by decide),
      Function.update_of_ne (show (18 : Fin 20)≠3 by decide),
      Function.update_of_ne (show (18 : Fin 20)≠0 by decide)] using h.2

theorem emitTag_eval (position : Fin 4) (value : Fin 3) (rest : List Bool) (r : Registers)
    (hr : r 0=tagBits value++rest) :
    (emitTag position).eval 5 ⟨.first,r⟩=
      some ⟨.halt,withIO r rest ((tagBits (anchorInverse position value)).reverse++r 3)⟩ := by
  let slot : Fin 2 → Fin 20 := ![0,3]
  have hi : Function.Injective slot := by decide
  have hsmall : (![tagBits value++rest,r 3] : RegisterFile 1)=(fun i => r (slot i)) := by
    funext i
    fin_cases i
    · exact hr.symm
    · rfl
  have hembed : Function.extend slot ![tagBits value++rest,r 3] r=r := by
    rw [hsmall]
    exact extend_registerFile_self slot hi r
  have hv : (![rest,(tagBits (anchorInverse position value)).reverse++r 3] : RegisterFile 1)=
      Function.update (Function.update ![tagBits value++rest,r 3] 0 rest)
        1 ((tagBits (anchorInverse position value)).reverse++r 3) := by
    funext i
    fin_cases i <;> simp
  have hfinal : Function.extend slot ![rest,(tagBits (anchorInverse position value)).reverse++r 3] r=
      withIO r rest ((tagBits (anchorInverse position value)).reverse++r 3) := by
    rw [hv,← update_extend_registers slot hi,← update_extend_registers slot hi,hembed]
    rfl
  have he := eval_mapRegisters (AnchorTag.program position) slot hi r 5
    ⟨.first,![tagBits value++rest,r 3]⟩
  rw [AnchorTag.eval_tag] at he
  simpa only [emitTag,WordConfig.mapRegisters,hembed,hfinal,Option.map_some] using he

theorem emitTag_runs (n : Nat) (reference r : Registers) (h : Good n reference r)
    (position : Fin 4) (value : Fin 3) (rest : List Bool)
    (hr : reference 0=tagBits value++rest) :
    (emitTag position).Runs 6 r
      (Result n reference rest ((tagBits (anchorInverse position value)).reverse++reference 3)) := by
  have hr0 := h.1 0 (by decide) (by decide) (by decide)
  have hr3 := h.1 3 (by decide) (by decide) (by decide)
  have he := emitTag_eval position value rest r (hr0.trans hr)
  rw [hr3] at he
  have hh : (emitTag position).Runs 5 r
      (Result n reference rest ((tagBits (anchorInverse position value)).reverse++reference 3)) :=
    ⟨_,he,withIO_good n reference r _ _ h⟩
  exact hh.mono (by omega)

theorem skipTag_runs (n : Nat) (reference r : Registers) (h : Good n reference r)
    (value : Fin 3) (rest : List Bool) (hr : reference 0=tagBits value++rest) :
    skipTag.Runs 6 r (Result n reference rest (reference 3)) := by
  have hr0 := h.1 0 (by decide) (by decide) (by decide)
  have hr3 := h.1 3 (by decide) (by decide) (by decide)
  have he := skipTag_eval value rest r (hr0.trans hr)
  have hu : withIO r rest (reference 3)=Function.update r 0 rest := by
    unfold withIO
    have hget : Function.update r (0 : Fin 20) rest 3=reference 3 := by simpa using hr3
    simpa only [hget] using Function.update_eq_self (3 : Fin 20) (Function.update r 0 rest)
  rw [← hu] at he
  have hh : skipTag.Runs 3 r (Result n reference rest (reference 3)) :=
    ⟨_,he,withIO_good n reference r _ _ h⟩
  exact hh.mono (by omega)

theorem halt_runs (n : Nat) (reference r : Registers) (h : Good n reference r) (budget : Nat)
    (hb : 1≤budget) : (haltProgram 19).Runs budget r (Result n reference (reference 0) (reference 3)) := by
  have heq : withIO reference (reference 0) (reference 3)=reference := by simp [withIO]
  have hh : (haltProgram 19).Runs 1 r (Result n reference (reference 0) (reference 3)) := by
    refine ⟨⟨(),r⟩,rfl,?_⟩
    simpa only [Result,heq] using h
  exact hh.mono hb

theorem guard_runs {Q R : Type} (n a b : Nat) (i j : Fin 20)
    (hi : Function.Injective (comparisonSlots i j)) (reference r : Registers) (h : Good n reference r)
    (ha : r i=List.replicate a true) (hb : r j=List.replicate b true) (han : a≤n) (hbn : b≤n)
    (outcome : Ordering) (yes : WordProgram 19 Q) (no : WordProgram 19 R)
    (budget : Nat) (post : Registers → Prop)
    (hyes : compareTerminal (comparisonSlots i j) (.second (.second (UnaryCompare.result a b)))=some outcome →
      ∀ r,Good n reference r → yes.Runs budget r post)
    (hno : compareTerminal (comparisonSlots i j) (.second (.second (UnaryCompare.result a b)))≠some outcome →
      ∀ r,Good n reference r → no.Runs budget r post) :
    (compareGuard (comparisonSlots i j) outcome yes no).Runs (26*(n+1)+budget) r post := by
  let next := UnaryCompare.compareRegisters (comparisonSlots i j) a b r
  have hn := comparison_good n a b i j reference r h han hbn
  have hclock : (r (comparisonSlots i j 2)).length+(r (comparisonSlots i j 3)).length+
      (r (comparisonSlots i j 4)).length+7*a+7*b+2*min a b+25 ≤ 25*(n+1) := by
    apply compareClock_local _ a b n r
    · simpa [comparisonSlots] using h.2.1
    · simpa [comparisonSlots] using h.2.2.1
    · simpa [comparisonSlots] using h.2.2.2
    · exact han
    · exact hbn
  by_cases hf : compareTerminal (comparisonSlots i j) (.second (.second (UnaryCompare.result a b)))=some outcome
  · have hr := runs_compareGuard_yes (comparisonSlots i j) hi outcome yes no a b r budget post
      (by simpa [comparisonSlots] using ha) (by simpa [comparisonSlots] using hb) hf (hyes hf next hn)
    exact hr.mono (by omega)
  · have hr := runs_compareGuard_no (comparisonSlots i j) hi outcome yes no a b r budget post
      (by simpa [comparisonSlots] using ha) (by simpa [comparisonSlots] using hb) hf (hno hf next hn)
    exact hr.mono (by omega)

end QuartetApprox.AnchorInputMachine
