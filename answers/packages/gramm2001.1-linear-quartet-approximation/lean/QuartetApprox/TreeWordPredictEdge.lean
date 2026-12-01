module
public import QuartetApprox.TreeWordPredictSelect
@[expose] public section
namespace QuartetApprox.TreeWordPredictEdge
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 8000
set_option synthInstance.maxSize 30000

def program {K b : Nat} (slot : Fin 32 → Fin (K+1)) (profile current flag loc : Fin (K+1))
    (anchor : Fin b → Fin (K+1)) (t : Tree Nat) (e : Finset Nat)
    (bound : Nat) (value : Fin (bound+1)) :=
  sequence (TreeWordWriteUnary.program 1 1 flag)
    (sequence (TreeWordPredictPairs.program slot profile current flag anchor t e)
      (TreeWordPredictSelect.program bound value flag loc))
def clock (b S : Nat) :=
  (TreeWordTemplate.pairIndices b).length*(TreeWordPredictPair.clock S+1)+20*(S+1)+3

theorem runs_edge {K b : Nat} (slot : Fin 32 → Fin (K+1)) (hi : Function.Injective slot)
    (profile current flag loc : Fin (K+1)) (anchor : Fin b → Fin (K+1))
    (outsideProfile : ∀ j,profile≠slot j) (outsideCurrent : ∀ j,current≠slot j)
    (outsideAnchor : ∀ i j,anchor i≠slot j) (outsideFlag : ∀ j,flag≠slot j)
    (outsideLoc : ∀ j,loc≠slot j) (locFlag : loc≠flag)
    (flagProfile : profile≠flag) (flagCurrent : current≠flag) (flagAnchor : ∀ i,anchor i≠flag)
    (t : Tree Nat) (e : Finset Nat) (bound : Nat) (value : Fin (bound+1))
    (n S x : Nat) (labels : Fin b → Nat) (ordered : StrictMono labels) (fresh : ∀ i,x≠labels i)
    (hx : x<n) (hn : ∀ i,labels i<n) (nS : n ≤ S) (oneS : 1 ≤ S) (boundS : bound ≤ S)
    (data : Profile) (r : RegisterFile K) (input : r profile=inputCode 3 n data)
    (currentWord : r current=unary x) (anchorWords : ∀ i,r (anchor i)=unary (labels i))
    (small : WordBound S r) :
    (program slot profile current flag loc anchor t e bound value).Runs (clock b S) r (fun final =>
      WordBound S final ∧
      final loc=(if TreeWordTemplate.matching labels x t e data then unary value.val else r loc) ∧
      ∀ k,k≠flag → k≠loc → (¬∃ a,slot a=k) → final k=r k) := by
  obtain ⟨first,hfirst,heq,hsmall⟩ := TreeWordWriteUnary.runs_write 1 1 flag S oneS r small
  have hprofile : first.registers profile=inputCode 3 n data := by
    simpa only [heq,Function.update_of_ne flagProfile] using input
  have hcurrent : first.registers current=unary x := by
    simpa only [heq,Function.update_of_ne flagCurrent] using currentWord
  have hanchors (i : Fin b) : first.registers (anchor i)=unary (labels i) := by
    simpa only [heq,Function.update_of_ne (flagAnchor i)] using anchorWords i
  have hflag : first.registers flag=TreeWordPredictPairs.flagWord true := by
    simp [heq,unary,TreeWordPredictPairs.flagWord]
  obtain ⟨middle,hpairs,hmsmall,hmflag,hmframe⟩ := TreeWordPredictPairs.runs_pairs slot hi
    profile current flag anchor outsideProfile outsideCurrent outsideAnchor outsideFlag
    flagProfile flagCurrent flagAnchor t e n S x labels ordered fresh hx hn nS data
    first.registers hprofile hcurrent hanchors true hflag hsmall
  have hmflag' : middle.registers flag=TreeWordPredictPairs.flagWord
      (TreeWordTemplate.matching labels x t e data) := by simpa only [Bool.true_and] using hmflag
  obtain ⟨final,hselect,hfinal,hfsmall⟩ := TreeWordPredictSelect.runs_select bound value flag loc S
    boundS (TreeWordTemplate.matching labels x t e data) middle.registers hmflag' hmsmall
  have hs := sequence_eval (TreeWordPredictPairs.program slot profile current flag anchor t e)
    (TreeWordPredictSelect.program bound value flag loc) _ _ _ _ _ hpairs hselect
  have hall := sequence_eval (TreeWordWriteUnary.program 1 1 flag)
    (sequence (TreeWordPredictPairs.program slot profile current flag anchor t e)
      (TreeWordPredictSelect.program bound value flag loc)) _ _ _ _ _ hfirst hs
  have ht : 10*(S+1)+
      (((TreeWordTemplate.pairIndices b).length*(TreeWordPredictPair.clock S+1)+1)+10*(S+1)+1)+1=
      clock b S := by unfold clock; omega
  rw [ht] at hall
  refine ⟨_,hall,hfsmall,?_,?_⟩
  · change final.registers loc= _
    rw [hfinal]
    have hloc := hmframe loc locFlag (by rintro ⟨a,h⟩; exact outsideLoc a h.symm)
    rw [heq,Function.update_of_ne locFlag] at hloc
    cases TreeWordTemplate.matching labels x t e data <;> simp [hloc]
  · intro k hk hl ho
    change final.registers k=r k
    rw [hfinal]
    have hf := hmframe k hk ho
    rw [heq,Function.update_of_ne hk] at hf
    cases TreeWordTemplate.matching labels x t e data <;>
      simpa only [Bool.false_eq_true,ite_false,ite_true,Function.update_of_ne hl] using hf

end QuartetApprox.TreeWordPredictEdge
