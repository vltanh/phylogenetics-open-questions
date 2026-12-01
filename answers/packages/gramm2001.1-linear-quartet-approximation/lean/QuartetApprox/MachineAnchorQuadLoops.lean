module
public import QuartetApprox.MachineAnchorSecond
@[expose] public section
namespace QuartetApprox.AnchorInputMachine
open WordProgram

def allGroups (n : Nat) (data : Profile) (x : Nat) := groupValues n (secondGroups n x data) 0
def allEmits (n a : Nat) (data : Profile) (x : Nat) := (List.range n).flatMap (secondEmits n a x data)
def allMutable := groupMutable secondMutable (![1,8,12] : Fin 3 → Fin 20) 4

theorem quadrupleLoops_runs (n a : Nat) (data : Profile) (suffix : List (Fin 3))
    (han : a≤n) (reference : Registers)
    (hn : reference 1=List.replicate n true) (ha : reference 2=List.replicate a true)
    (hsource : reference 0=tagStream (groupValues n (allGroups n data) 0++suffix))
    (hsmall : Small n reference) :
    quadrupleLoops.Runs (600*(n+1)^5) reference
      (GroupPost n (allEmits n a data) suffix reference allMutable 4 8 12) := by
  let slot : Fin 3 → Fin 20 := ![1,8,12]
  have hgroup : ∀ current : Nat,current<n → ∀ r : Registers,
      MutableFrame (groupMutable secondMutable slot 4) r reference → Small n r →
      r 1=List.replicate n true → r 4=List.replicate current true → ∀ tail : List (Fin 3),
      r 0=tagStream (allGroups n data current++tail) →
      secondLoop.Runs (500*(n+1)^4) r (fun final => MutableFrame secondMutable final r ∧
        Small n final ∧ final 0=tagStream tail ∧ final 3=(tagStream (allEmits n a data current)).reverse++r 3) := by
    intro current hc r hframe hs hnCurrent hcurrent tail hsourceCurrent
    have hA : r 2=List.replicate a true := (hframe 2 (by decide)).trans ha
    have hr := secondLoop_runs n a current data tail han (by omega) r hnCurrent
      hA hcurrent (by simpa only [allGroups] using hsourceCurrent) hs
    exact hr.post (fun final hp => ⟨hp.1,hp.2.1,hp.2.2.1,by simpa only [allEmits] using hp.2.2.2.1⟩)
  have hr := groupLoop_runs secondLoop slot (by decide) rfl 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    secondMutable (by decide) (by decide) (by decide) (by decide) n (500*(n+1)^4)
    (allGroups n data) (allEmits n a data) suffix reference hn hsmall hsource hgroup
  have hh : quadrupleLoops.Runs (n*(500*(n+1)^4+15)+16) reference
      (GroupPost n (allEmits n a data) suffix reference allMutable 4 8 12) := by
    simpa [quadrupleLoops,allMutable,slot] using hr
  exact hh.mono (by nlinarith [Nat.zero_le (n^2),Nat.zero_le (n^3),Nat.zero_le (n^4),Nat.zero_le (n^5)])

end QuartetApprox.AnchorInputMachine
