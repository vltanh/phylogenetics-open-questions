module
public import QuartetApprox.TreeWordVertexLoops
public import QuartetApprox.TreeWordTripleScore
@[expose] public section
namespace QuartetApprox.TreeWordVertexInput
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def program := sequence TreeWordTripleScore.setup TreeWordVertexLoops.program
def writes := insert (18 : Fin 32) (insert 19 TreeWordVertexLoops.writes)
def clock (S : Nat) := 150*(S+1)^2

/-- Parse the actual source header and construct its canonical local
vertices, preserving the complete ordered profile stream for routing. -/
theorem vertices_runs (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (e : Finset Nat) (he : e∈edgeNames B) (n S : Nat) (sub : extra⊆Finset.range n)
    (nS : n ≤ S) (data : Profile) (r : RegisterFile 31) (input : r 18=inputCode 3 n data)
    (array : r 15=encodeWords (TreeWordClassAt.words (TreeWordRouteData.classes B extra loc e n)))
    (small : StreamSmall S (18 : Fin 32) 20 r) (oldAcc : (r 20).length ≤ S) :
    program.Runs (clock S) r (fun final => StreamFrame writes final r ∧
      StreamSmall S (18 : Fin 32) 20 final ∧
      final 18=tagStream ((choose 3 (List.range n)).map data) ∧
      final 20=(encodeWords ((TreeWordLocalInput.vertices extra loc e).map unary)).reverse ∧ final 19=unary n) := by
  let r0 := TreeWordTripleScore.setupRegisters n data r
  have hsetup := TreeWordTripleScore.eval_setup n data r input
  have hloop := TreeWordVertexLoops.vertices_runs n S (TreeWordRouteData.classes B extra loc e n)
    (TreeWordRouteData.classes_length _ _ _ _ _) nS ((choose 3 (List.range n)).map data) r0
    (by simpa [r0,TreeWordTripleScore.setupRegisters,Function.update] using array)
    (TreeWordTripleScore.setup_small n S data r nS small)
    (by simp [r0,TreeWordTripleScore.setupRegisters])
    (by simp [r0,TreeWordTripleScore.setupRegisters,Function.update])
    (by simp [r0,TreeWordTripleScore.setupRegisters,Function.update])
  obtain ⟨final,heval,hpost⟩ := hloop
  have hall := sequence_eval TreeWordTripleScore.setup TreeWordVertexLoops.program _ _ _ _ _ hsetup heval
  have hr : program.Runs (TreeWordTripleScore.setupClock n r+TreeWordVertexLoops.clock S+1) r
      (fun final => StreamFrame writes final r ∧ StreamSmall S (18 : Fin 32) 20 final ∧
        final 18=tagStream ((choose 3 (List.range n)).map data) ∧
        final 20=(encodeWords ((TreeWordLocalInput.vertices extra loc e).map unary)).reverse ∧ final 19=unary n) := by
    refine ⟨final.mapState .second,?_,?_,hpost.2.1,?_,?_,?_⟩
    · rw [show program.start=.first TreeWordTripleScore.setup.start from rfl]
      simpa only [program,WordConfig.mapState] using hall
    · intro j hj
      have h18 : j≠18 := by intro h; subst j; exact hj (by decide)
      have h19 : j≠19 := by intro h; subst j; exact hj (by decide)
      have h20 : j≠20 := by intro h; subst j; exact hj (by decide)
      have hout : j∉TreeWordVertexLoops.writes := fun h => hj (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      simpa only [r0,TreeWordTripleScore.setupRegisters,Function.update_of_ne h18,
        Function.update_of_ne h19,Function.update_of_ne h20,WordConfig.mapState] using hpost.1 j hout
    · simpa [r0,TreeWordTripleScore.setupRegisters,Function.update,WordConfig.mapState] using hpost.2.2.1
    · simpa only [TreeWordVertexData.vertices_eq B extra loc e he n sub,WordConfig.mapState] using hpost.2.2.2
    · simpa only [r0,TreeWordTripleScore.setupRegisters,Function.update_self,WordConfig.mapState]
        using hpost.1 19 (by decide)
  exact hr.mono (by
    have h19 := small 19 (by decide) (by decide)
    dsimp only [clock,TreeWordTripleScore.setupClock,TreeWordVertexLoops.clock]
    nlinarith [Nat.zero_le (S*S)])

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.TreeWordVertexInput
