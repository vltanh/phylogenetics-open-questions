module
public import QuartetApprox.TreeWordMinimum
public import QuartetApprox.MachineWordRangeFold
@[expose] public section
namespace QuartetApprox.TreeWordAnchor
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

abbrev Registers := RegisterFile 65

def candidateSlots : Fin 23 → Fin 66 :=
  ![15,44,36,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,41,42,43]
def scoreSlots : Fin 32 → Fin 66 := fun i => ⟨i.val,by omega⟩
def minimumSlots : Fin 44 → Fin 66 := fun i => ⟨i.val,by omega⟩
def candidateCopySlots : Fin 3 → Fin 66 := ![34,15,37]
def profileCopySlots : Fin 3 → Fin 66 := ![34,18,37]
def initTreeSlots : Fin 3 → Fin 66 := ![15,32,41]
def initScoreSlots : Fin 3 → Fin 66 := ![20,33,42]
def outputSlots : Fin 3 → Fin 66 := ![32,0,37]
def loopSlots : Fin 3 → Fin 66 := ![35,64,65]

theorem candidateSlots_injective : Function.Injective candidateSlots := by decide
theorem scoreSlots_injective : Function.Injective scoreSlots := by
  intro i j h
  exact Fin.ext (congrArg (fun x : Fin 66 => x.val) h)
theorem minimumSlots_injective : Function.Injective minimumSlots := by
  intro i j h
  exact Fin.ext (congrArg (fun x : Fin 66 => x.val) h)
theorem copySlots_injective : Function.Injective candidateCopySlots ∧ Function.Injective profileCopySlots ∧
    Function.Injective initTreeSlots ∧ Function.Injective initScoreSlots ∧ Function.Injective outputSlots ∧
    Function.Injective loopSlots := by decide

def copyCandidate := copyProgram candidateCopySlots
def copyProfile := copyProgram profileCopySlots
def scoreProgram := TreeWordScore.program.mapRegisters scoreSlots
def minimumProgram := TreeWordMinimum.program.mapRegisters minimumSlots
def initializeBest := sequence (copyProgram initTreeSlots) (copyProgram initScoreSlots)
def output := copyProgram outputSlots

def wordBound (L : Nat) : Nat := 3*(L+1)^2

theorem wordBound_positive (L : Nat) : 1≤ wordBound L := by
  have hp : 0< (L+1)^2 := by positivity
  unfold wordBound
  omega

theorem wordBound_input (L : Nat) : L≤ wordBound L := by unfold wordBound; nlinarith [Nat.zero_le (L*L)]

theorem inputCode_n_le (n : Nat) (data : Profile) : n≤ (inputCode 4 n data).length := by
  rw [inputCode_length_tagStream]
  omega

theorem tree_code_bound (n : Nat) (data : Profile) (t : Tree Nat) (valid : onLabels n t) :
    (outputCode t).length≤ wordBound (inputCode 4 n data).length := by
  have hn := inputCode_n_le n data
  have h := outputCode_polynomial n t valid
  have hp : (n+1)^2≤ ((inputCode 4 n data).length+1)^2 := by gcongr
  exact h.trans (Nat.mul_le_mul_left 3 hp)

theorem score_bound (n : Nat) (data : Profile) (t : Tree Nat) :
    score 4 n data t≤ (inputCode 4 n data).length := by
  have hs : score 4 n data t≤ (choose 4 (List.range n)).length := List.length_filter_le _ _
  rw [inputCode_length_tagStream]
  omega

theorem copy_wordBound {K : Nat} (slot : Fin 3 → Fin (K+1)) (S : Nat) (r : RegisterFile K)
    (h : WordBound S r) : WordBound S (copyRegisters slot r) := by
  exact WordBound.update S _ (WordBound.update S r h (slot 2) [] (by simp)) (slot 1) (r (slot 0)) (h _)

theorem copy_runs {K : Nat} (slot : Fin 3 → Fin (K+1)) (hi : Function.Injective slot)
    (S : Nat) (r : RegisterFile K) (h : WordBound S r) :
    (copyProgram slot).Runs (10*(S+1)) r
      (fun final => final=copyRegisters slot r ∧ WordBound S final) := by
  have he := copyProgram_eval slot hi r
  have hr : (copyProgram slot).Runs
      ((r (slot 1)).length+(r (slot 2)).length+7*(r (slot 0)).length+10) r
      (fun final => final=copyRegisters slot r ∧ WordBound S final) :=
    ⟨_,he,rfl,copy_wordBound slot S r h⟩
  exact hr.mono (by have h0 := h (slot 0); have h1 := h (slot 1); have h2 := h (slot 2); omega)

end QuartetApprox.TreeWordAnchor
