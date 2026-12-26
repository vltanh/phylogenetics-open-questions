module
public import QuartetApprox.TreeWordInstallRun
public import QuartetApprox.TreeWordInstallParse
public import QuartetApprox.TreeWordInstallMeaning
public import QuartetApprox.MinCutWordBackendMachine
@[expose] public section
namespace QuartetApprox.TreeWordInstall.Full
open WordProgram MinCut.Word Fixed

def inputWord (anchors : List Nat) (trees : List (Tree Nat)) : List Bool :=
  encodeWords [encodeWords (anchors.map TreeWordRelabel.unary),encodeWords (trees.map outputCode)]
def outSlots : Fin 3 → Fin 16 := ![4,0,12]
theorem outSlots_injective : Function.Injective outSlots := by decide

def program (t : Tree Nat) := sequence Parse.program (sequence (clearProgram (14 : Fin 16))
  (sequence (FixedProgram.program t 0) (copyProgram outSlots)))
def coefficient (t : Tree Nat) := 1000*nodes t+100
def storage (t : Tree Nat) (L : Nat) := L+reserve L t

theorem program_finite (t : Tree Nat) : Finite (Control (program t)) := by
  haveI : Finite (Control (FixedProgram.program t 0)) := FixedProgram.program_finite t 0
  haveI : Fintype (Control (FixedProgram.program t 0)) := Fintype.ofFinite _
  dsimp only [program]
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem runs_storage (tailCorrect : FixedProgram.TailCorrect) (t : Tree Nat) (anchors : List Nat) (trees : List (Tree Nat))
    (valid : ∀ x∈labels t,x<anchors.length) (covered : nodes t≤trees.length) :
    (program t).Runs (coefficient t*(storage t (inputWord anchors trees).length+1)^2)
      (initialRegisters (inputWord anchors trees)) (fun out => out 0=outputCode (evaluate (anchorAt anchors) (localAt trees) t 0)) := by
  let L := (inputWord anchors trees).length
  let S := storage t L
  let file : RegisterFile 15 := initialRegisters (inputWord anchors trees)
  have initialBound : WordBound S file := by
    intro j
    by_cases h : j=0
    · subst j
      simp only [file,initialRegisters,ite_true]
      change L≤L+reserve L t
      omega
    · simp only [file,initialRegisters,h,ite_false,List.length_nil]
      omega
  have inputs := original_bounds anchors trees L (le_refl _)
  have run : (program t).Runs (40*(S+1)+(S+2+(1000*nodes t*(S+1)^2+10*(S+1)+1)+1)+1) file
      (fun out => out 0=outputCode (evaluate (anchorAt anchors) (localAt trees) t 0)) := by
    apply runs_sequence Parse.program _ (40*(S+1)) (S+2+(1000*nodes t*(S+1)^2+10*(S+1)+1)+1)
    apply (Parse.runs_program (encodeWords (anchors.map TreeWordRelabel.unary)) (encodeWords (trees.map outputCode)) file S initialBound
      (by simp only [file,initialRegisters,ite_true,inputWord])).post
    intro first hf
    apply runs_sequence (clearProgram (14 : Fin 16)) _ (S+2) (1000*nodes t*(S+1)^2+10*(S+1)+1)
    let middle := Function.update first (14 : Fin 16) []
    have clearRun : (clearProgram (14 : Fin 16)).Runs (S+2) first (fun out => out=middle) := by
      have h : (clearProgram (14 : Fin 16)).Runs ((first 14).length+2) first (fun out => out=middle) :=
        ⟨⟨true,middle⟩,eval_clearProgram (14 : Fin 16) first,rfl⟩
      exact h.mono (by have h := hf.2.2.2.1 14; omega)
    apply clearRun.post
    intro after ha
    subst after
    have midBound : WordBound S middle := hf.2.2.2.1.update S first 14 [] (by simp)
    have midAnchors : middle 1=encodeWords (anchors.map TreeWordRelabel.unary) := by simpa only [middle,Function.update_of_ne (show (1 : Fin 16)≠14 by decide)] using hf.2.1
    have midTrees : middle 2=encodeWords (trees.map outputCode) := by simpa only [middle,Function.update_of_ne (show (2 : Fin 16)≠14 by decide)] using hf.2.2.1
    have room : (middle 14).length+reserve L t≤S := by simp only [middle,Function.update_self,List.length_nil,zero_add]; dsimp only [S,storage]; omega
    apply runs_sequence (FixedProgram.program t 0) (copyProgram outSlots) (1000*nodes t*(S+1)^2) (10*(S+1))
    apply (FixedProgram.runs_program tailCorrect anchors trees L S t 0 middle midBound midAnchors midTrees valid
      (by simpa only [zero_add] using covered) inputs.1 inputs.2 room).post
    intro body hb
    apply (Copy.runs_program outSlots outSlots_injective body S hb.2.1).post
    intro out ho
    exact ho.1.trans hb.1
  apply run.mono
  change 40*(S+1)+(S+2+(1000*nodes t*(S+1)^2+10*(S+1)+1)+1)+1≤coefficient t*(S+1)^2
  simp only [coefficient]
  nlinarith

set_option maxHeartbeats 3000000 in
theorem polynomial_storage (t : Tree Nat) : ∃ C d : Nat,∀ L,
    coefficient t*(storage t L+1)^2≤C*(L+1)^d := by
  obtain ⟨C,d,h⟩ := (polynomial_bounds t).2
  refine ⟨coefficient t*(C+2)^2,2*(d+1),?_⟩
  intro L
  let power := (L+1)^(d+1)
  have base : 1≤L+1 := by omega
  have lower : L+1≤power := by simpa only [pow_one] using pow_le_pow_right' base (show 1≤d+1 by omega)
  have grow : (L+1)^d≤power := pow_le_pow_right' base (show d≤d+1 by omega)
  have room := (h L).trans (Nat.mul_le_mul_left C grow)
  have bound : storage t L+1≤(C+2)*power := by dsimp only [storage]; nlinarith
  calc
    _≤coefficient t*((C+2)*power)^2 := Nat.mul_le_mul_left (coefficient t) (Nat.pow_le_pow_left bound 2)
    _=coefficient t*(C+2)^2*(L+1)^(2*(d+1)) := by dsimp only [power]; ring

theorem runs_polynomial (tailCorrect : FixedProgram.TailCorrect) (t : Tree Nat) :
    ∃ C d : Nat,∀ anchors : List Nat,∀ trees : List (Tree Nat),
      (∀ x∈labels t,x<anchors.length) → nodes t≤trees.length →
      (program t).Runs (C*((inputWord anchors trees).length+1)^d) (initialRegisters (inputWord anchors trees))
        (fun out => out 0=outputCode (evaluate (anchorAt anchors) (localAt trees) t 0)) := by
  obtain ⟨C,d,bound⟩ := polynomial_storage t
  exact ⟨C,d,fun anchors trees valid covered => (runs_storage tailCorrect t anchors trees valid covered).mono (bound _)⟩

theorem uniform_machine (tailCorrect : FixedProgram.TailCorrect) (t : Tree Nat) :
    ∃ M : Machine,∃ C d : Nat,∀ anchors : List Nat,∀ trees : List (Tree Nat),
      (∀ x∈labels t,x<anchors.length) → nodes t≤trees.length →
      QuartetApprox.executes M (inputWord anchors trees) (outputCode (evaluate (anchorAt anchors) (localAt trees) t 0))
        (C*((inputWord anchors trees).length+1)^d) := by
  obtain ⟨C,d,run⟩ := runs_polynomial tailCorrect t
  haveI : Finite (Control (program t)) := program_finite t
  haveI : Fintype (Control (program t)) := Fintype.ofFinite _
  exact ⟨(program t).machine,compilerConstant 15 C,2*d+2,fun anchors trees valid covered =>
    BackendMachine.executes_of_runs (program t) (inputWord anchors trees) _ C d (run anchors trees valid covered)⟩

end QuartetApprox.TreeWordInstall.Full
