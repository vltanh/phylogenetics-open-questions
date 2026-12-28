module
public import QuartetApprox.TreeWordProfileLoops
public import QuartetApprox.TreeWordTripleScore
@[expose] public section
namespace QuartetApprox.TreeWordProfileLookup
open WordProgram
open TreeWordRelabel (unary)
open TreeWordScoreGuard (Registers)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def scan := sequence TreeWordTripleScore.setup TreeWordProfileLoops.program
def moveSlots : Fin 2 → Fin 32 := ![20,18]
def move := WordMove.program.mapRegisters moveSlots
def program := sequence scan move
def writes := insert (19 : Fin 32) TreeWordProfileLoops.allWrites
def clock (S : Nat) := 700*(S+1)^4

/-- Retrieve one original profile entry from the literal encoded source.
The target labels survive and the result is the original two-bit tag. -/
theorem lookup_runs (n S a b c : Nat) (ha : a<n) (hb : b<n) (hc : c<n)
    (strict : TreeWordTripleData.StrictTriple a b c) (nS : n ≤ S) (data : Profile) (r : Registers)
    (input : r 18=inputCode 3 n data)
    (saved : ∀ i,r (TreeWordProfileMatch.targetSlots i)=unary (![a,b,c] i))
    (small : StreamSmall S (18 : Fin 32) 20 r) (oldAcc : (r 20).length ≤ S) :
    program.Runs (clock S) r (fun final => StreamFrame writes final r ∧
      StreamSmall S (18 : Fin 32) 20 final ∧ final 20=[] ∧ final 18=tagBits (data [a,b,c])) := by
  let r0 := TreeWordTripleScore.setupRegisters n data r
  have hsetup := TreeWordTripleScore.eval_setup n data r input
  have saved0 (i : Fin 3) : r0 (TreeWordProfileMatch.targetSlots i)=unary (![a,b,c] i) := by
    have h := saved i
    fin_cases i <;> simpa [r0,TreeWordTripleScore.setupRegisters,TreeWordProfileMatch.targetSlots,Function.update] using h
  have hloop := TreeWordProfileLoops.lookup_runs n S a b c ha hb hc strict nS data r0 saved0
    (TreeWordTripleScore.setup_small n S data r nS small)
    (by simp [r0,TreeWordTripleScore.setupRegisters])
    (by simp [r0,TreeWordTripleScore.setupRegisters,Function.update])
  obtain ⟨middle,he,hpost⟩ := hloop
  have hsource : middle.registers 20=(tagBits (data [a,b,c])).reverse := by
    simpa [r0,TreeWordTripleScore.setupRegisters,Function.update] using hpost.2.2.2
  let out := Function.update (Function.update middle.registers (20 : Fin 32) []) 18 (tagBits (data [a,b,c]))
  have hmove : move.eval 6 ⟨move.start,middle.registers⟩=some ⟨.halt,out⟩ := by
    rw [show move.start=.read from rfl]
    have hm := TreeWordEncodeSaved.move_saved moveSlots (by decide) (tagBits (data [a,b,c])).reverse [] middle.registers
      hsource hpost.2.2.1
    simpa only [move,moveSlots,Matrix.cons_val,tagBits,List.length_reverse,List.length_cons,List.length_nil,
      List.reverse_reverse,List.append_nil,out] using hm
  have hscan := sequence_eval TreeWordTripleScore.setup TreeWordProfileLoops.program _ _ _ _ _ hsetup he
  have hall := sequence_eval scan move _ _ _ _ _ hscan hmove
  have hrun : program.Runs (TreeWordTripleScore.setupClock n r+TreeWordProfileLoops.allClock S+1+6+1) r
      (fun final => StreamFrame writes final r ∧ StreamSmall S (18 : Fin 32) 20 final ∧
        final 20=[] ∧ final 18=tagBits (data [a,b,c])) := by
    refine ⟨⟨.second .halt,out⟩,?_,?_,?_,?_,?_⟩
    · rw [show program.start=.first (.first TreeWordTripleScore.setup.start) from rfl]
      simpa only [program,WordConfig.mapState] using hall
    · intro j hj
      have h18 : j≠18 := by intro h; subst j; exact hj (by decide)
      have h19 : j≠19 := by intro h; subst j; exact hj (by decide)
      have h20 : j≠20 := by intro h; subst j; exact hj (by decide)
      have hout : j∉TreeWordProfileLoops.allWrites := fun h => hj (Finset.mem_insert_of_mem h)
      simpa only [out,r0,TreeWordTripleScore.setupRegisters,Function.update_of_ne h18,
        Function.update_of_ne h19,Function.update_of_ne h20] using hpost.1 j hout
    · intro j h18 h20
      simpa only [out,Function.update_of_ne h18,Function.update_of_ne h20] using hpost.2.1 j h18 h20
    · simp [out,Function.update]
    · simp only [out,Function.update_self]
  exact hrun.mono (by
    have h19 := small 19 (by decide) (by decide)
    have hloops := TreeWordProfileLoops.allClock_polynomial S
    dsimp only [clock,TreeWordTripleScore.setupClock]
    nlinarith [Nat.zero_le (S^2),Nat.zero_le (S^3),Nat.zero_le (S^4)])

theorem lookup_runs_saved {K : Nat} (slot : Fin 32 → Fin (K+1)) (hi : Function.Injective slot)
    (n S a b c : Nat) (ha : a<n) (hb : b<n) (hc : c<n)
    (strict : TreeWordTripleData.StrictTriple a b c) (nS : n ≤ S) (data : Profile) (r : RegisterFile K)
    (input : r (slot 18)=inputCode 3 n data)
    (saved : ∀ i,r (slot (TreeWordProfileMatch.targetSlots i))=unary (![a,b,c] i))
    (small : StreamSmall S (18 : Fin 32) 20 (fun i => r (slot i))) (oldAcc : (r (slot 20)).length ≤ S) :
    (program.mapRegisters slot).Runs (clock S) r (fun final =>
      StreamFrame writes (fun i => final (slot i)) (fun i => r (slot i)) ∧
      StreamSmall S (18 : Fin 32) 20 (fun i => final (slot i)) ∧
      final (slot 20)=[] ∧ final (slot 18)=tagBits (data [a,b,c]) ∧
      ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
  let smallFile : Registers := fun i => r (slot i)
  obtain ⟨final,he,hpost⟩ := lookup_runs n S a b c ha hb hc strict nS data smallFile input saved small oldAcc
  have hembed : Function.extend slot smallFile r=r := extend_registerFile_self slot hi r
  have hrestrict : (fun i => Function.extend slot final.registers r (slot i))=final.registers := by
    funext i; exact hi.extend_apply final.registers r i
  have hh := eval_mapRegisters program slot hi r (clock S) ⟨program.start,smallFile⟩
  rw [he,Option.map_some] at hh
  refine ⟨final.mapRegisters slot r,?_,?_,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,hembed] using hh
  · simpa only [WordConfig.mapRegisters,hrestrict] using hpost.1
  · simpa only [WordConfig.mapRegisters,hrestrict] using hpost.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.2
  · intro j hj
    exact Function.extend_apply' _ _ _ hj

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.TreeWordProfileLookup
