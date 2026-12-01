module
public import QuartetApprox.TreeWordGlobalEvaluate
@[expose] public section
namespace QuartetApprox.TreeWordGlobal
open WordProgram
set_option maxRecDepth 16000
set_option synthInstance.maxSize 60000

def initialTreeSlots (b R : Nat) : Fin 3 → Fin (registers b R+1) :=
  fun i => minimumSlot b R (![15,32,41] i)
def initialScoreSlots (b R : Nat) : Fin 3 → Fin (registers b R+1) :=
  fun i => minimumSlot b R (![20,33,42] i)
def initializeBestProgram (b R : Nat) :=
  sequence (copyProgram (initialTreeSlots b R)) (copyProgram (initialScoreSlots b R))

theorem initialTreeSlots_injective (b R : Nat) : Function.Injective (initialTreeSlots b R) :=
  (minimumSlot_injective b R).comp (by decide : Function.Injective (fun i : Fin 3 => (![15,32,41] i : Fin 44)))
theorem initialScoreSlots_injective (b R : Nat) : Function.Injective (initialScoreSlots b R) :=
  (minimumSlot_injective b R).comp (by decide : Function.Injective (fun i : Fin 3 => (![20,33,42] i : Fin 44)))

theorem initialize_best_runs (b R S : Nat) (r : RegisterFile (registers b R)) (small : WordBound S r) :
    (initializeBestProgram b R).Runs (20*(S+1)+1) r (fun final =>
      final (minimumSlot b R 32)=r (slot b R 15) ∧ final (minimumSlot b R 33)=r (slot b R 20) ∧
      WordBound S final ∧ ∀ j,44 ≤ j.val → final j=r j) := by
  obtain ⟨tree,htree,htreeEq,htreeSmall⟩ := TreeWordAnchor.copy_runs (initialTreeSlots b R)
    (initialTreeSlots_injective b R) S r small
  obtain ⟨score,hscore,hscoreEq,hscoreSmall⟩ := TreeWordAnchor.copy_runs (initialScoreSlots b R)
    (initialScoreSlots_injective b R) S tree.registers htreeSmall
  have hall := sequence_eval (copyProgram (initialTreeSlots b R)) (copyProgram (initialScoreSlots b R))
    _ _ _ _ _ htree hscore
  rw [show 10*(S+1)+10*(S+1)+1=20*(S+1)+1 by omega] at hall
  refine ⟨score.mapState .second,?_,?_,?_,hscoreSmall,?_⟩
  · rw [show (initializeBestProgram b R).start=.first (copyProgram (initialTreeSlots b R)).start from rfl]
    simpa only [initializeBestProgram,WordConfig.mapState] using hall
  · change score.registers (minimumSlot b R 32)=r (slot b R 15)
    rw [hscoreEq,copyRegisters_frame (initialScoreSlots b R) tree.registers (minimumSlot b R 32)
      ((minimumSlot_injective b R).ne (show (32 : Fin 44)≠33 by decide))
      ((minimumSlot_injective b R).ne (show (32 : Fin 44)≠42 by decide)),htreeEq]
    exact copyRegisters_target (initialTreeSlots b R) r
  · change score.registers (minimumSlot b R 33)=r (slot b R 20)
    rw [hscoreEq]
    change copyRegisters (initialScoreSlots b R) tree.registers ((initialScoreSlots b R) 1)=r (slot b R 20)
    rw [copyRegisters_target,htreeEq]
    exact copyRegisters_frame (initialTreeSlots b R) r (slot b R 20)
      ((minimumSlot_injective b R).ne (show (20 : Fin 44)≠32 by decide))
      ((minimumSlot_injective b R).ne (show (20 : Fin 44)≠41 by decide))
  · intro j hj
    change score.registers j=r j
    have hneq (i : Fin 44) : j≠minimumSlot b R i := by
      intro he
      have hv := congrArg Fin.val he
      change j.val=i.val at hv
      have hi := i.isLt
      omega
    rw [hscoreEq,copyRegisters_frame (initialScoreSlots b R) tree.registers j (hneq 33) (hneq 42),htreeEq]
    exact copyRegisters_frame (initialTreeSlots b R) r j (hneq 32) (hneq 41)

end QuartetApprox.TreeWordGlobal
