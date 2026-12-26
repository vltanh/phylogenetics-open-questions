module
public import QuartetApprox.TreeWordLocalBackend
public import QuartetApprox.TreeWordChainPrefix
@[expose] public section
namespace QuartetApprox.TreeWordLocalStore
open WordProgram
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def slots {K : Nat} (slot : Fin 32 → Fin (K+1)) (acc : Fin (K+1)) : Fin 4 → Fin (K+1) :=
  ![slot 0,acc,slot 12,slot 13]
def program {K : Nat} (slot : Fin 32 → Fin (K+1)) (acc : Fin (K+1)) :=
  TreeWordEncodeSaved.program.mapRegisters (slots slot acc)

theorem slots_injective {K : Nat} (slot : Fin 32 → Fin (K+1)) (hi : Function.Injective slot)
    (acc : Fin (K+1)) (outside : ∀ i,acc≠slot i) : Function.Injective (slots slot acc) := by
  have h01 := outside 0
  have h12 := outside 12
  have h13 := outside 13
  have h10 := Ne.symm h01
  have h21 := Ne.symm h12
  have h31 := Ne.symm h13
  have h0a := hi.ne (show (0 : Fin 32)≠12 by decide)
  have h0b := hi.ne (show (0 : Fin 32)≠13 by decide)
  have hab := hi.ne (show (12 : Fin 32)≠13 by decide)
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all [slots]

/-- Store the literal returned local tree code in the installer's
self-delimiting array, preserving the code and all other saved words. -/
theorem runs_store {K : Nat} (slot : Fin 32 → Fin (K+1)) (hi : Function.Injective slot)
    (acc : Fin (K+1)) (outside : ∀ i,acc≠slot i) (S : Nat) (r : RegisterFile K)
    (small : WordBound S r) (space : (encodeWord (r (slot 0))++r acc).length ≤ S) :
    (program slot acc).Runs (20*(S+1)) r (fun final =>
      final acc=encodeWord (r (slot 0))++r acc ∧ WordBound S final ∧
      ∀ j,j≠acc → j≠slot 12 → j≠slot 13 → final j=r j) := by
  have he := TreeWordEncodeSaved.eval_encode_saved (slots slot acc) (slots_injective slot hi acc outside) r
  have hr : (program slot acc).Runs ((r (slot 12)).length+(r (slot 13)).length+12*(r (slot 0)).length+17) r
      (fun final => final acc=encodeWord (r (slot 0))++r acc ∧ WordBound S final ∧
        ∀ j,j≠acc → j≠slot 12 → j≠slot 13 → final j=r j) := by
    refine ⟨_,he,?_,?_,?_⟩
    · simp only [TreeWordEncodeSaved.framedResult,slots,Matrix.cons_val,Function.update_self]
    · change WordBound S (Function.update (Function.update (Function.update r (slot 12) []) (slot 13) []) acc
        (encodeWord (r (slot 0))++r acc))
      exact WordBound.update S _ (WordBound.update S _ (WordBound.update S r small (slot 12) [] (by simp))
        (slot 13) [] (by simp)) acc _ space
    · intro j ha h12 h13
      simp only [WordConfig.mapRegisters,TreeWordEncodeSaved.framedResult,slots,Matrix.cons_val,
        Function.update_of_ne ha,Function.update_of_ne h12,Function.update_of_ne h13]
  exact hr.mono (by have h0 := small (slot 0); have h12 := small (slot 12); have h13 := small (slot 13); omega)

end QuartetApprox.TreeWordLocalStore
