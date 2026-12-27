module
public import QuartetApprox.TreeWordGlobalBody
@[expose] public section
namespace QuartetApprox.TreeWordGlobal
open WordProgram

def outputSlots (b R : Nat) : Fin 3 → Fin (registers b R+1) := fun i => minimumSlot b R (![32,0,12] i)
def outputProgram (b R : Nat) := copyProgram (outputSlots b R)
theorem outputSlots_injective (b R : Nat) : Function.Injective (outputSlots b R) :=
  (minimumSlot_injective b R).comp (by decide : Function.Injective (fun i : Fin 3 => (![32,0,12] i : Fin 44)))

theorem output_runs (b R E n S : Nat) (data : Profile) (baseline : ℚ) (history : List Token)
    (r : RegisterFile (registers b R)) (small : WordBound S r) (code : Code b R E n data baseline history r) :
    (outputProgram b R).Runs (10*(S+1)) r (fun final =>
      final 0=final (minimumSlot b R 32) ∧ Code b R E n data baseline history final) := by
  obtain ⟨final,he,eq,bound⟩ := TreeWordAnchor.copy_runs (outputSlots b R) (outputSlots_injective b R) S r small
  refine ⟨final,he,?_,?_⟩
  · change final.registers 0=final.registers (minimumSlot b R 32)
    rw [eq]
    exact (copyRegisters_target (outputSlots b R) r).trans (copyRegisters_source (outputSlots b R) (outputSlots_injective b R) r).symm
  · apply code.congr_reads
    intro j hj
    rw [eq]
    apply copyRegisters_frame (outputSlots b R) r j
    · intro heq
      have hv := congrArg Fin.val heq
      have hh := reads_ge32 b R j hj
      change j.val=0 at hv
      omega
    · intro heq
      have hv := congrArg Fin.val heq
      have hh := reads_ge32 b R j hj
      change j.val=12 at hv
      omega

end QuartetApprox.TreeWordGlobal
