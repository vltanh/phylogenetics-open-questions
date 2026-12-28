module
public import QuartetApprox.MinCutWordCapacityData
public import QuartetApprox.MachineWordRuns
@[expose] public section
namespace QuartetApprox.MinCut.Word.CapacityGate
open WordProgram
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def work : Finset (Fin 16) := {10,11,12,13,14}
def Core (r reference : RegisterFile 15) : Prop := ∀ j,j∉work → r j=reference j
def Good (S : Nat) (reference r : RegisterFile 15) : Prop := Core r reference ∧ WordBound S r
def setAcc (r : RegisterFile 15) (k : Nat) := Function.update r (3 : Fin 16) (List.replicate k true)
def Result (S : Nat) (reference : RegisterFile 15) (k : Nat) := Good S (setAcc reference k)
def comparisonSlots (i j : Fin 16) : Fin 5 → Fin 16 := ![i,j,10,11,12]
def copySlots : Fin 3 → Fin 16 := ![9,13,14]
def addSlots : Fin 2 → Fin 16 := ![13,3]
theorem copySlots_injective : Function.Injective copySlots := by decide
theorem addSlots_injective : Function.Injective addSlots := by decide
def addWeight := sequence (copyProgram copySlots) (addProgram addSlots)

theorem good_self (S : Nat) (r : RegisterFile 15) (bound : WordBound S r) : Good S r r := ⟨by intro j _; rfl,bound⟩

theorem comparison_good (S a b : Nat) (i j : Fin 16) (reference r : RegisterFile 15)
    (h : Good S reference r) (ha : a≤S) (hb : b≤S) :
    Good S reference (UnaryCompare.compareRegisters (comparisonSlots i j) a b r) := by
  refine ⟨?_,compareRegisters_size _ a b S r h.2 ha hb⟩
  intro k hk
  have hn : k≠10 ∧ k≠11 ∧ k≠12 ∧ k≠13 ∧ k≠14 := by
    simpa only [work,Finset.mem_insert,Finset.mem_singleton,not_or] using hk
  exact (UnaryCompare.compareRegisters_frame _ a b r k hn.1 hn.2.1 hn.2.2.1).trans (h.1 k hk)

theorem halt_runs (S acc : Nat) (reference r : RegisterFile 15) (h : Good S reference r)
    (saved : reference 3=List.replicate acc true) : (haltProgram 15).Runs 1 r (Result S reference acc) := by
  have hs : setAcc reference acc=reference := by
    unfold setAcc
    rw [← saved]
    exact Function.update_eq_self _ _
  exact ⟨⟨(),r⟩,rfl,by simpa only [Result,hs] using h⟩

theorem add_runs (S acc weight : Nat) (reference r : RegisterFile 15) (h : Good S reference r)
    (saved : reference 3=List.replicate acc true) (value : reference 9=List.replicate weight true)
    (size : acc+weight≤S) : addWeight.Runs (15*(S+1)) r (Result S reference (acc+weight)) := by
  have hr3 : r 3=List.replicate acc true := (h.1 3 (by decide)).trans saved
  have hr9 : r 9=List.replicate weight true := (h.1 9 (by decide)).trans value
  let copied := copyRegisters copySlots r
  have hc := copyProgram_eval copySlots copySlots_injective r
  have h13 : copied 13=List.replicate weight true := (copyRegisters_target copySlots r).trans hr9
  have h3 : copied 3=List.replicate acc true := (copyRegisters_frame copySlots r 3 (by decide) (by decide)).trans hr3
  have ha := eval_add addSlots addSlots_injective weight acc copied h13 h3
  have hall := sequence_eval (copyProgram copySlots) (addProgram addSlots) _ _ _ _ _ hc ha
  let out := addRegisters addSlots weight acc copied
  have outBound : WordBound S out := by
    dsimp only [out,addRegisters]
    exact ((AugmentMatrix.copy_bound copySlots r S h.2).update _ _ _ [] (by simp)).update _ _ _ _ (by simp; omega)
  have hr : addWeight.Runs ((r 13).length+(r 14).length+7*weight+10+(2*weight+2)+1) r
      (Result S reference (acc+weight)) := by
    refine ⟨⟨.second .halt,out⟩,?_,?_,outBound⟩
    · simpa only [addWeight,copySlots,Matrix.cons_val,hr9,List.length_replicate,WordProgram.sequence,WordConfig.mapState,out] using hall
    · intro j hj
      by_cases hj3 : j=3
      · subst j
        simp [out,addRegisters,addSlots,setAcc,Nat.add_comm]
      · have hn : j≠10 ∧ j≠11 ∧ j≠12 ∧ j≠13 ∧ j≠14 := by
          simpa only [work,Finset.mem_insert,Finset.mem_singleton,not_or] using hj
        change out j=setAcc reference (acc+weight) j
        rw [show out j=copied j from addRegisters_frame addSlots weight acc copied j hn.2.2.2.1 hj3]
        change copyRegisters copySlots r j=setAcc reference (acc+weight) j
        rw [copyRegisters_frame copySlots r j hn.2.2.2.1 hn.2.2.2.2]
        simpa only [setAcc,Function.update_of_ne hj3] using h.1 j hj
  exact hr.mono (by have h13 := h.2 13; have h14 := h.2 14; omega)

theorem guard_runs {Q R : Type} (S : Nat) (i j : Fin 16)
    (hi : Function.Injective (comparisonSlots i j)) (iRead : i∉work) (jRead : j∉work)
    (a b : Nat) (reference r : RegisterFile 15) (h : Good S reference r)
    (ha : reference i=List.replicate a true) (hb : reference j=List.replicate b true)
    (yes : WordProgram 15 Q) (no : WordProgram 15 R) (T : Nat) (post : RegisterFile 15 → Prop)
    (hyes : a=b → ∀ r,Good S reference r → yes.Runs T r post)
    (hno : a≠b → ∀ r,Good S reference r → no.Runs T r post) :
    (compareGuard (comparisonSlots i j) .eq yes no).Runs (26*(S+1)+T) r post := by
  have rA : r i=List.replicate a true := (h.1 i iRead).trans ha
  have rB : r j=List.replicate b true := (h.1 j jRead).trans hb
  have aS : a≤S := by simpa only [rA,List.length_replicate] using h.2 i
  have bS : b≤S := by simpa only [rB,List.length_replicate] using h.2 j
  have next := comparison_good S a b i j reference r h aS bS
  have clock := compareClock_linear (comparisonSlots i j) a b S r h.2 rA rB
  by_cases same : a=b
  · have hr := runs_compareGuard_yes (comparisonSlots i j) hi .eq yes no a b r T post rA rB
      ((compareTerminal_eq _ a b).mpr same) (hyes same _ next)
    exact hr.mono (by omega)
  · have hr := runs_compareGuard_no (comparisonSlots i j) hi .eq yes no a b r T post rA rB
      (fun hh => same ((compareTerminal_eq _ a b).mp hh)) (hno same _ next)
    exact hr.mono (by omega)

def ordered (i j : Fin 16) := compareGuard (comparisonSlots 0 i) .eq
  (compareGuard (comparisonSlots 1 j) .eq addWeight (haltProgram 15)) (haltProgram 15)

theorem ordered_runs (S a b u v weight acc : Nat) (i j : Fin 16)
    (first : i=6 ∨ i=7) (second : j=6 ∨ j=7) (reference r : RegisterFile 15) (h : Good S reference r)
    (ha : reference 0=List.replicate a true) (hb : reference 1=List.replicate b true)
    (hu : reference i=List.replicate u true) (hv : reference j=List.replicate v true)
    (hw : reference 9=List.replicate weight true) (hacc : reference 3=List.replicate acc true)
    (size : acc+weight≤S) :
    (ordered i j).Runs (80*(S+1)) r (Result S reference (acc+(if a=u ∧ b=v then weight else 0))) := by
  have hi : Function.Injective (comparisonSlots 0 i) := by rcases first with rfl|rfl <;> decide
  have hj : Function.Injective (comparisonSlots 1 j) := by rcases second with rfl|rfl <;> decide
  have iRead : i∉work := by rcases first with rfl|rfl <;> decide
  have jRead : j∉work := by rcases second with rfl|rfl <;> decide
  apply Runs.mono (budget := 26*(S+1)+41*(S+1))
  · apply guard_runs S 0 i hi (by decide) iRead a u reference r h ha hu _ _ (41*(S+1)) _
    · intro hau current hc
      have inner := guard_runs S 1 j hj (by decide) jRead b v reference current hc hb hv addWeight
        (haltProgram 15) (15*(S+1)) (Result S reference (acc+(if a=u ∧ b=v then weight else 0)))
        (by intro hbv actual hg; simpa only [hau,hbv,and_self,ite_true] using add_runs S acc weight reference actual hg hacc hw size)
        (by intro hbv actual hg; simpa only [hbv,and_false,ite_false,Nat.add_zero] using (halt_runs S acc reference actual hg hacc).mono (by omega))
      exact inner.mono (by omega)
    · intro hau current hc
      simpa only [hau,false_and,ite_false,Nat.add_zero] using (halt_runs S acc reference current hc hacc).mono (by omega)
  · omega

end QuartetApprox.MinCut.Word.CapacityGate
