module
public import QuartetApprox.MachineAnchorThird
@[expose] public section
namespace QuartetApprox.AnchorInputMachine
open WordProgram

def secondGroups (n x : Nat) (data : Profile) (y : Nat) := groupValues n (thirdGroups n x y data) 0
def secondEmits (n a x : Nat) (data : Profile) (y : Nat) :=
  (List.range n).flatMap (thirdEmits n a x y data)
def secondMutable := groupMutable thirdMutable (![1,9,13] : Fin 3 → Fin 20) 5

theorem secondLoop_runs (n a x : Nat) (data : Profile) (suffix : List (Fin 3))
    (han : a≤n) (hxn : x≤n) (reference : Registers)
    (hn : reference 1=List.replicate n true) (ha : reference 2=List.replicate a true)
    (hx : reference 4=List.replicate x true)
    (hsource : reference 0=tagStream (groupValues n (secondGroups n x data) 0++suffix))
    (hsmall : Small n reference) :
    secondLoop.Runs (500*(n+1)^4) reference
      (GroupPost n (secondEmits n a x data) suffix reference secondMutable 5 9 13) := by
  let slot : Fin 3 → Fin 20 := ![1,9,13]
  have hgroup : ∀ current : Nat,current<n → ∀ r : Registers,
      MutableFrame (groupMutable thirdMutable slot 5) r reference → Small n r →
      r 1=List.replicate n true → r 5=List.replicate current true → ∀ tail : List (Fin 3),
      r 0=tagStream (secondGroups n x data current++tail) →
      thirdLoop.Runs (400*(n+1)^3) r (fun final => MutableFrame thirdMutable final r ∧
        Small n final ∧ final 0=tagStream tail ∧ final 3=(tagStream (secondEmits n a x data current)).reverse++r 3) := by
    intro current hc r hframe hs hnCurrent hcurrent tail hsourceCurrent
    have hA : r 2=List.replicate a true := (hframe 2 (by decide)).trans ha
    have hX : r 4=List.replicate x true := (hframe 4 (by decide)).trans hx
    have hr := thirdLoop_runs n a x current data tail han hxn (by omega) r hnCurrent
      hA hX hcurrent (by simpa only [secondGroups] using hsourceCurrent) hs
    exact hr.post (fun final hp => ⟨hp.1,hp.2.1,hp.2.2.1,by simpa only [secondEmits] using hp.2.2.2.1⟩)
  have hr := groupLoop_runs thirdLoop slot (by decide) rfl 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    thirdMutable (by decide) (by decide) (by decide) (by decide) n (400*(n+1)^3)
    (secondGroups n x data) (secondEmits n a x data) suffix reference hn hsmall hsource hgroup
  have hh : secondLoop.Runs (n*(400*(n+1)^3+15)+16) reference
      (GroupPost n (secondEmits n a x data) suffix reference secondMutable 5 9 13) := by
    simpa [secondLoop,secondMutable,slot] using hr
  exact hh.mono (by nlinarith [Nat.zero_le (n^2),Nat.zero_le (n^3),Nat.zero_le (n^4)])

end QuartetApprox.AnchorInputMachine
