module
public import QuartetApprox.TreeWordGlobalCandidate
@[expose] public section
namespace QuartetApprox.TreeWordGlobal
open WordProgram TreeWordClasses
open TreeWordRelabel (unary)
set_option maxRecDepth 12000
set_option synthInstance.maxSize 60000

theorem minimum_protected (b R : Nat) (i : Fin 44) (hi : 32 ≤ i.val) :
    LoopProtected (layout b R) (loop b R) (minimumSlot b R i) := by
  have upper := i.isLt
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro he; have hv := congrArg Fin.val he; change i.val=47 at hv; omega
  · intro he; have hv := congrArg Fin.val he; change i.val=48 at hv; omega
  · intro j he
    have hv := congrArg Fin.val he
    change i.val=j.val at hv
    have hj := j.isLt
    omega
  · intro he; have hv := congrArg Fin.val he; change i.val=46 at hv; omega
  · intro he; have hv := congrArg Fin.val he; change i.val=51 at hv; omega
  · intro he; have hv := congrArg Fin.val he; change i.val=52 at hv; omega
  · intro he; have hv := congrArg Fin.val he; change i.val=53 at hv; omega

theorem minimum_ne_buffers (b R : Nat) (i : Fin 44) :
    minimumSlot b R i≠localBuffer b R ∧ minimumSlot b R i≠anchorBuffer b R := by
  have upper := i.isLt
  constructor <;> intro he <;> have hv := congrArg Fin.val he
  · change i.val=54 at hv; omega
  · change i.val=55 at hv; omega

def minimumProgram (b R : Nat) := TreeWordMinimum.program.mapRegisters (minimumSlot b R)
def selected (n : Nat) (data : Profile) (candidate best : Tree Nat) :=
  if score 3 n data candidate < score 3 n data best then candidate else best

theorem selected_score (n : Nat) (data : Profile) (candidate best : Tree Nat) :
    score 3 n data (selected n data candidate best)=min (score 3 n data candidate) (score 3 n data best) := by
  by_cases h : score 3 n data candidate < score 3 n data best
  · simp only [selected,h,ite_true,Nat.min_eq_left (Nat.le_of_lt h)]
  · rw [selected,if_neg h]
    exact (Nat.min_eq_right (by omega : score 3 n data best ≤ score 3 n data candidate)).symm

theorem minimum_runs (b R n S : Nat) (data : Profile) (candidate best : Tree Nat)
    (candidateValid : onLabels n candidate) (bestValid : onLabels n best)
    (r : RegisterFile (registers b R)) (small : WordBound S r)
    (candidateWord : r (slot b R 15)=outputCode candidate)
    (candidateScore : r (slot b R 20)=unary (score 3 n data candidate))
    (bestWord : r (minimumSlot b R 32)=outputCode best)
    (bestScore : r (minimumSlot b R 33)=unary (score 3 n data best)) :
    (minimumProgram b R).Runs (TreeWordMinimum.clock S) r (fun final =>
      onLabels n (selected n data candidate best) ∧
      final (minimumSlot b R 32)=outputCode (selected n data candidate best) ∧
      final (minimumSlot b R 33)=unary (score 3 n data (selected n data candidate best)) ∧
      WordBound S final ∧ ∀ j,44 ≤ j.val → final j=r j) := by
  obtain ⟨final,he,hword,hscore,hframe,hsmall⟩ := TreeWordMinimum.minimum_runs_saved
    (minimumSlot b R) (minimumSlot_injective b R) (score 3 n data candidate) (score 3 n data best) S r
      candidateScore bestScore (fun i _ => small (minimumSlot b R i))
  have candidateWord' : r (minimumSlot b R 15)=outputCode candidate := candidateWord
  refine ⟨final,he,?_,?_,?_,?_,?_⟩
  · unfold selected
    split <;> assumption
  · rw [hword,candidateWord',bestWord]
    unfold selected
    split <;> rfl
  · rw [hscore,selected_score]
  · intro j
    by_cases hj : ∃ i∈TreeWordMinimum.reads,minimumSlot b R i=j
    · obtain ⟨i,hi,rfl⟩ := hj
      exact hsmall i hi
    · have hnot : ¬∃ i∈TreeWordMinimum.writes,minimumSlot b R i=j := by
        rintro ⟨i,hi,heq⟩
        have subset : TreeWordMinimum.writes⊆TreeWordMinimum.reads := by decide
        exact hj ⟨i,subset hi,heq⟩
      rw [hframe j hnot]
      exact small j
  · intro j hj
    exact hframe j (by
      rintro ⟨i,_,heq⟩
      have hv := congrArg Fin.val heq
      change i.val=j.val at hv
      have hi := i.isLt
      omega)

end QuartetApprox.TreeWordGlobal
