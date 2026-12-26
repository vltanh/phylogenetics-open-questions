module
public import QuartetApprox.TreeWordRouteLoops
public import QuartetApprox.TreeWordTripleScore
@[expose] public section
namespace QuartetApprox.TreeWordRouteRequests
open WordProgram
open TreeWordRelabel (unary)
open TreeWordScoreGuard (Registers)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def streamProgram := sequence TreeWordTripleScore.setup TreeWordRouteLoops.program
def reverseSlots : Fin 2 → Fin 32 := ![20,18]
def reverse := WordMove.program.mapRegisters reverseSlots
def program := sequence streamProgram reverse
def writes := insert (19 : Fin 32) TreeWordRouteLoops.allWrites
def streamClock (S : Nat) := 1100*(S+1)^4
def clock (S : Nat) := 1500*(S+1)^4

theorem stream_runs (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (e : Finset Nat) (he : e∈edgeNames B) (n S : Nat) (nS : n ≤ S) (data : Profile) (r : Registers)
    (input : r 18=inputCode 3 n data)
    (array : r 15=encodeWords (TreeWordClassAt.words (TreeWordRouteData.classes B extra loc e n)))
    (small : StreamSmall S (18 : Fin 32) 20 r) (oldAcc : (r 20).length ≤ S) :
    streamProgram.Runs (streamClock S) r
      (fun final => StreamFrame writes final r ∧ StreamSmall S (18 : Fin 32) 20 final ∧
        final 18=[] ∧ final 20=
          (encodeWords ((TreeWordLocalInput.requests B extra loc (completeRequests n data) e).map
            TreeWordLocalInput.requestWord)).reverse) := by
  let r0 := TreeWordTripleScore.setupRegisters n data r
  have hsetup := TreeWordTripleScore.eval_setup n data r input
  have hloop := TreeWordRouteLoops.requests_runs B extra loc e he n S nS data r0
    (by simpa [r0,TreeWordTripleScore.setupRegisters,Function.update] using array)
    (TreeWordTripleScore.setup_small n S data r nS small)
    (by simp [r0,TreeWordTripleScore.setupRegisters])
    (by simp [r0,TreeWordTripleScore.setupRegisters,Function.update])
  obtain ⟨final,heval,hpost⟩ := hloop
  have hall := sequence_eval TreeWordTripleScore.setup TreeWordRouteLoops.program _ _ _ _ _ hsetup heval
  have hr : streamProgram.Runs (TreeWordTripleScore.setupClock n r+TreeWordRouteLoops.allClock S+1) r
      (fun final => StreamFrame writes final r ∧ StreamSmall S (18 : Fin 32) 20 final ∧
        final 18=[] ∧ final 20=
          (encodeWords ((TreeWordLocalInput.requests B extra loc (completeRequests n data) e).map
            TreeWordLocalInput.requestWord)).reverse) := by
    refine ⟨final.mapState .second,?_,?_,hpost.2.1,hpost.2.2.1,?_⟩
    · rw [show streamProgram.start=.first TreeWordTripleScore.setup.start from rfl]
      simpa only [streamProgram,WordConfig.mapState] using hall
    · intro j hj
      have h18 : j≠18 := by intro h; subst j; exact hj (by decide)
      have h19 : j≠19 := by intro h; subst j; exact hj (by decide)
      have h20 : j≠20 := by intro h; subst j; exact hj (by decide)
      have hout : j∉TreeWordRouteLoops.allWrites := fun h => hj (Finset.mem_insert_of_mem h)
      have hframe := hpost.1 j hout
      simpa only [r0,TreeWordTripleScore.setupRegisters,Function.update_of_ne h18,
        Function.update_of_ne h19,Function.update_of_ne h20,WordConfig.mapState] using hframe
    · simpa [r0,TreeWordTripleScore.setupRegisters,WordConfig.mapState,Function.update] using hpost.2.2.2
  exact hr.mono (by
    have h19 := small 19 (by decide) (by decide)
    have hloops := TreeWordRouteLoops.allClock_polynomial S
    dsimp only [streamClock,TreeWordTripleScore.setupClock]
    nlinarith [Nat.zero_le (S^2),Nat.zero_le (S^3),Nat.zero_le (S^4)])

theorem requestBytes_length (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (e : Finset Nat) (n S : Nat) (sub : extra⊆Finset.range n) (data : Profile)
    (inputSize : (inputCode 3 n data).length ≤ S) :
    (encodeWords ((TreeWordLocalInput.requests B extra loc (completeRequests n data) e).map
      TreeWordLocalInput.requestWord)).length ≤ 100*(S+1)^2 := by
  have hwire := TreeWordLocalInput.complete_input_length n data B extra sub loc e
  have hsub : (encodeWords ((TreeWordLocalInput.requests B extra loc (completeRequests n data) e).map
      TreeWordLocalInput.requestWord)).length ≤
      (TreeWordLocalInput.inputWord B extra loc (completeRequests n data) e).length := by
    simp only [TreeWordLocalInput.inputWord,encodeWords_cons,encodeWords_nil,List.length_append,
      encodeWord_length,List.length_nil]
    omega
  have hp := Nat.pow_le_pow_left (show (inputCode 3 n data).length+1 ≤ S+1 by omega) 2
  exact hsub.trans (hwire.trans (Nat.mul_le_mul_left 100 hp))

/-- Exact request-byte frontend: parse the original profile header, scan
all strict triples, route the actual wanted requests, and restore the
agreed forward self-delimiting request stream at register18. -/
theorem requests_runs (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (e : Finset Nat) (he : e∈edgeNames B) (n S : Nat) (sub : extra⊆Finset.range n)
    (nS : n ≤ S) (data : Profile) (r : Registers) (input : r 18=inputCode 3 n data)
    (inputSize : (inputCode 3 n data).length ≤ S)
    (array : r 15=encodeWords (TreeWordClassAt.words (TreeWordRouteData.classes B extra loc e n)))
    (small : StreamSmall S (18 : Fin 32) 20 r) (oldAcc : (r 20).length ≤ S) :
    program.Runs (clock S) r
      (fun final => StreamFrame writes final r ∧ StreamSmall S (18 : Fin 32) 20 final ∧
        final 20=[] ∧ final 18=
          encodeWords ((TreeWordLocalInput.requests B extra loc (completeRequests n data) e).map
            TreeWordLocalInput.requestWord)) := by
  let bytes := encodeWords ((TreeWordLocalInput.requests B extra loc (completeRequests n data) e).map
    TreeWordLocalInput.requestWord)
  obtain ⟨middle,hmid,hpost⟩ := stream_runs B extra loc e he n S nS data r input array small oldAcc
  have hmove := TreeWordEncodeSaved.move_saved reverseSlots (by decide) bytes.reverse [] middle.registers
    hpost.2.2.2 hpost.2.2.1
  let out := Function.update (Function.update middle.registers (20 : Fin 32) []) (18 : Fin 32) bytes
  have hmove' : reverse.eval (2*bytes.length+2) ⟨reverse.start,middle.registers⟩=some ⟨.halt,out⟩ := by
    rw [show reverse.start=.read from rfl]
    simpa only [reverse,reverseSlots,Matrix.cons_val_zero,Matrix.cons_val_one,List.length_reverse,
      List.reverse_reverse,List.append_nil,out] using hmove
  have hall := sequence_eval streamProgram reverse _ _ _ _ _ hmid hmove'
  have hr : program.Runs (streamClock S+(2*bytes.length+2)+1) r
      (fun final => StreamFrame writes final r ∧ StreamSmall S (18 : Fin 32) 20 final ∧
        final 20=[] ∧ final 18=bytes) := by
    refine ⟨⟨.second .halt,out⟩,?_,?_,?_,?_,?_⟩
    · rw [show program.start=.first streamProgram.start from rfl]
      simpa only [program,WordConfig.mapState] using hall
    · intro j hj
      have h18 : j≠18 := by intro h; subst j; exact hj (by decide)
      have h20 : j≠20 := by intro h; subst j; exact hj (by decide)
      simpa only [out,Function.update_of_ne h18,Function.update_of_ne h20] using hpost.1 j hj
    · intro j h18 h20
      simpa only [out,Function.update_of_ne h18,Function.update_of_ne h20] using hpost.2.1 j h18 h20
    · simp [out,Function.update]
    · simp only [out,Function.update_self]
  exact hr.mono (by
    have hb : bytes.length ≤ 100*(S+1)^2 := requestBytes_length B extra loc e n S sub data inputSize
    dsimp only [clock,streamClock]
    nlinarith [Nat.zero_le (S^2),Nat.zero_le (S^3),Nat.zero_le (S^4)])

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.TreeWordRouteRequests
