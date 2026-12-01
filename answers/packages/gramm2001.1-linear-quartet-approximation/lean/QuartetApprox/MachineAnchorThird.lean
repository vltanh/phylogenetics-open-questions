module
public import QuartetApprox.MachineAnchorFourthFrame
@[expose] public section
namespace QuartetApprox.AnchorInputMachine
open WordProgram

def thirdGroups (n x y : Nat) (data : Profile) (z : Nat) := fourthValues n x y z data 0
def thirdEmits (n a x y : Nat) (data : Profile) (z : Nat) :=
  selectedFourthValues a x y z data (List.range n)
def thirdMutable := groupMutable fourthMutable (![1,10,14] : Fin 3 → Fin 20) 6

theorem thirdLoop_runs (n a x y : Nat) (data : Profile) (suffix : List (Fin 3))
    (han : a≤n) (hxn : x≤n) (hyn : y≤n) (reference : Registers)
    (hn : reference 1=List.replicate n true) (ha : reference 2=List.replicate a true)
    (hx : reference 4=List.replicate x true) (hy : reference 5=List.replicate y true)
    (hsource : reference 0=tagStream (groupValues n (thirdGroups n x y data) 0++suffix))
    (hsmall : Small n reference) :
    thirdLoop.Runs (400*(n+1)^3) reference
      (GroupPost n (thirdEmits n a x y data) suffix reference thirdMutable 6 10 14) := by
  let slot : Fin 3 → Fin 20 := ![1,10,14]
  have hgroup : ∀ current : Nat,current<n → ∀ r : Registers,
      MutableFrame (groupMutable fourthMutable slot 6) r reference → Small n r →
      r 1=List.replicate n true → r 6=List.replicate current true → ∀ tail : List (Fin 3),
      r 0=tagStream (thirdGroups n x y data current++tail) →
      fourthLoop.Runs (300*(n+1)^2) r (fun final => MutableFrame fourthMutable final r ∧
        Small n final ∧ final 0=tagStream tail ∧ final 3=(tagStream (thirdEmits n a x y data current)).reverse++r 3) := by
    intro current hc r hframe hs hnCurrent hcurrent tail hsourceCurrent
    have hA : r 2=List.replicate a true := (hframe 2 (by decide)).trans ha
    have hX : r 4=List.replicate x true := (hframe 4 (by decide)).trans hx
    have hY : r 5=List.replicate y true := (hframe 5 (by decide)).trans hy
    have hwork : WorkBound n r := ⟨hs 16 (by decide) (by decide),hs 17 (by decide) (by decide),hs 18 (by decide) (by decide)⟩
    have hprivate := And.intro (hs 7 (by decide) (by decide))
      (And.intro (hs 11 (by decide) (by decide)) (hs 15 (by decide) (by decide)))
    have hr := fourthLoop_runs n a x y current data tail han hxn hyn (by omega) r hnCurrent
      hA hX hY hcurrent (by simpa only [thirdGroups] using hsourceCurrent) hwork hprivate
    exact hr.post (fun final hp => ⟨
      FourthPost.frame n a x y current data tail (r 3) r final hp,
      FourthPost.small n a x y current data tail (r 3) r final hs hp,
      hp.2.1,by simpa only [thirdEmits] using hp.2.2.1⟩)
  have hr := groupLoop_runs fourthLoop slot (by decide) rfl 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    fourthMutable (by decide) (by decide) (by decide) (by decide) n (300*(n+1)^2)
    (thirdGroups n x y data) (thirdEmits n a x y data) suffix reference hn hsmall hsource hgroup
  have hh : thirdLoop.Runs (n*(300*(n+1)^2+15)+16) reference
      (GroupPost n (thirdEmits n a x y data) suffix reference thirdMutable 6 10 14) := by
    simpa [thirdLoop,thirdMutable,slot] using hr
  exact hh.mono (by nlinarith [Nat.zero_le (n^2),Nat.zero_le (n^3)])

end QuartetApprox.AnchorInputMachine
