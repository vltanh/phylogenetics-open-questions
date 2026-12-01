module
public import QuartetApprox.TreeWordVertexBody
@[expose] public section
namespace QuartetApprox.TreeWordVertexFrame
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def slots : Fin 9 → Fin 32 := ![1,15,4,5,8,9,10,11,20]
theorem slots_injective : Function.Injective slots := by decide
def program := TreeWordVertexBody.program.mapRegisters slots
def writes : Finset (Fin 32) := {4,5,8,9,10,11,20}

theorem runs (classes : List (Fin 3)) (x : Nat) (hx : x<classes.length) (S : Nat) (r : RegisterFile 31)
    (small : StreamSmall S (18 : Fin 32) 20 r)
    (array : r 15=encodeWords (TreeWordClassAt.words classes)) (source : r 1=unary x) :
    program.Runs (70*(S+1)) r (fun final => StreamFrame writes final r ∧
      StreamSmall S (18 : Fin 32) 20 final ∧ final 18=r 18 ∧
      final 20=(TreeWordVertexBody.emits classes[x] x).reverse++r 20) := by
  let smallFile : RegisterFile 8 := fun i => r (slots i)
  have hs (i : Fin 9) (hi : i≠8) : (smallFile i).length ≤ S := by
    have h18 : slots i≠18 := by fin_cases i <;> decide
    have h20 : slots i≠20 := slots_injective.ne hi
    exact small _ h18 h20
  obtain ⟨final,he,hpost⟩ := TreeWordVertexBody.runs classes x hx S smallFile hs array source
  have hembed : Function.extend slots smallFile r=r := extend_registerFile_self slots slots_injective r
  have hh := eval_mapRegisters TreeWordVertexBody.program slots slots_injective r (70*(S+1))
    ⟨TreeWordVertexBody.program.start,smallFile⟩
  rw [he,Option.map_some] at hh
  let out := Function.extend slots final.registers r
  have inside (i : Fin 9) : out (slots i)=final.registers i := slots_injective.extend_apply _ _ i
  have outside (j : Fin 32) (hj : ¬∃ i,slots i=j) : out j=r j := Function.extend_apply' _ _ _ hj
  have hframe : StreamFrame writes out r := by
    intro j hj
    by_cases hi : ∃ i,slots i=j
    · obtain ⟨i,rfl⟩ := hi
      rw [inside]
      have saved : i=0 ∨ i=1 := by
        fin_cases i <;> first | decide | exact False.elim (hj (by simp [writes,slots]))
      rcases saved with rfl | rfl
      · exact hpost.2.2.1
      · exact hpost.2.2.2.1
    · exact outside j hi
  have hsmall : StreamSmall S (18 : Fin 32) 20 out := by
    intro j h18 h20
    by_cases hi : ∃ i,slots i=j
    · obtain ⟨i,rfl⟩ := hi
      rw [inside]
      exact hpost.2.1 i (by intro heq; subst i; exact h20 rfl)
    · rw [outside j hi]
      exact small j h18 h20
  refine ⟨final.mapRegisters slots r,?_,hframe,hsmall,hframe 18 (by decide),?_⟩
  · simpa only [program,WordProgram.mapRegisters,WordConfig.mapRegisters,hembed] using hh
  · change out (slots 8)=(TreeWordVertexBody.emits classes[x] x).reverse++smallFile 8
    rw [inside]
    exact hpost.2.2.2.2

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.TreeWordVertexFrame
