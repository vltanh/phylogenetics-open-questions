module
public import QuartetApprox.MachineWordRuns
public import QuartetApprox.MachineAnchorEnumerate
@[expose] public section
namespace QuartetApprox.AnchorInputMachine
open WordProgram

/-- Fixed register layout:0 source tags;1 unary n;2 saved unary anchor;
3 reversed output;4..7 quadruple coordinates;8..11 loop counters;
12..15 loop copy work;16..18 comparison work;19 header work. -/
abbrev Registers := RegisterFile 19

def comparisonSlots (a b : Fin 20) : Fin 5 → Fin 20 := ![a,b,16,17,18]

theorem comparisonSlots_indices :
    Function.Injective (comparisonSlots 4 5) ∧ Function.Injective (comparisonSlots 5 6) ∧
    Function.Injective (comparisonSlots 6 7) ∧ Function.Injective (comparisonSlots 2 4) ∧
    Function.Injective (comparisonSlots 2 5) ∧ Function.Injective (comparisonSlots 2 6) ∧
    Function.Injective (comparisonSlots 2 7) := by decide

def skipTag : WordProgram 19 (Fin 3) where
  start := 0
  code q := if q=0 then .pop 0 2 1 1 else if q=1 then .pop 0 2 2 2 else .halt

theorem skipTag_eval (value : Fin 3) (rest : List Bool) (r : Registers)
    (hr : r 0=tagBits value++rest) :
    skipTag.eval 3 ⟨0,r⟩=some ⟨2,Function.update r 0 rest⟩ := by
  fin_cases value <;> simp [eval,step,skipTag,tagBits,hr,Function.update_idem]

def emitTag (position : Fin 4) := (AnchorTag.program position).mapRegisters (![0,3] : Fin 2 → Fin 20)

def anchorDispatch :=
  compareGuard (comparisonSlots 2 4) .eq (emitTag 0)
    (compareGuard (comparisonSlots 2 5) .eq (emitTag 1)
      (compareGuard (comparisonSlots 2 6) .eq (emitTag 2)
        (compareGuard (comparisonSlots 2 7) .eq (emitTag 3) skipTag)))

/-- All tuple coordinates come from ordinary word-register range loops.
Only strict tuples consume source tags. A tag is emitted precisely when
the saved anchor equals one of the four coordinates. -/
def quadBody :=
  compareGuard (comparisonSlots 4 5) .lt
    (compareGuard (comparisonSlots 5 6) .lt
      (compareGuard (comparisonSlots 6 7) .lt anchorDispatch (haltProgram 19))
      (haltProgram 19))
    (haltProgram 19)

set_option maxRecDepth 10000 in
theorem quadBody_finite : Finite (Control quadBody) := by infer_instance

end QuartetApprox.AnchorInputMachine
