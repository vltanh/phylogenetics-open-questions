module
public import QuartetApprox.TreeWordGlobalGuardData
@[expose] public section
namespace QuartetApprox.TreeWordGlobalGuard
open WordProgram TreeWordClasses
open TreeWordRelabel (unary)

theorem compareSlots_injective {K b : Nat} (l : Layout K b) (h : WellFormed l)
    (pair : Fin b×Fin b) (distinct : pair.1≠pair.2) : Function.Injective (compareSlots l pair) := by
  have ab : l.anchor pair.1≠l.anchor pair.2 := by
    intro he; exact distinct (Sum.inr.inj (h.saved_injective he))
  have a29 := h.anchor_outside pair.1 29
  have a30 := h.anchor_outside pair.1 30
  have a31 := h.anchor_outside pair.1 31
  have b29 := h.anchor_outside pair.2 29
  have b30 := h.anchor_outside pair.2 30
  have b31 := h.anchor_outside pair.2 31
  have s29 := h.slot_injective.ne (show (29 : Fin 32)≠30 by decide)
  have s30 := h.slot_injective.ne (show (29 : Fin 32)≠31 by decide)
  have s31 := h.slot_injective.ne (show (30 : Fin 32)≠31 by decide)
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all [compareSlots]

theorem compared_frame {K b : Nat} (l : Layout K b) (pair : Fin b×Fin b)
    (a c : Nat) (r : RegisterFile K) :
    StreamFrame (writes l) (UnaryCompare.compareRegisters (compareSlots l pair) a c r) r := by
  intro j outside
  have sep : j≠l.slot 29 ∧ j≠l.slot 30 ∧ j≠l.slot 31 := by
    simpa only [writes,Finset.mem_insert,Finset.mem_singleton,not_or] using outside
  exact UnaryCompare.compareRegisters_frame (compareSlots l pair) a c r j sep.1 sep.2.1 sep.2.2

theorem anchor_outside {K b : Nat} (l : Layout K b) (h : WellFormed l) (i : Fin b) :
    l.anchor i∉writes l := by
  simp only [writes,Finset.mem_insert,Finset.mem_singleton,not_or]
  exact ⟨h.anchor_outside i 29,h.anchor_outside i 30,h.anchor_outside i 31⟩

theorem eval_larger {K : Nat} {Q : Type} (P : WordProgram K Q) (a c : Nat)
    (initial final : WordConfig K Q) (run : P.eval a initial=some final) (le : a≤c) :
    P.eval c initial=some final := by
  simpa only [Nat.add_sub_of_le le] using P.eval_add_fuel a (c-a) initial final run

end QuartetApprox.TreeWordGlobalGuard
