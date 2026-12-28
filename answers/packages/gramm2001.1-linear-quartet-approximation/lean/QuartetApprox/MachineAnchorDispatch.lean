module
public import QuartetApprox.MachineAnchorBodySemantics
@[expose] public section
namespace QuartetApprox.AnchorInputMachine
open WordProgram

def dispatchFourth := compareGuard (comparisonSlots 2 7) .eq (emitTag 3) skipTag
def dispatchThird := compareGuard (comparisonSlots 2 6) .eq (emitTag 2) dispatchFourth
def dispatchSecond := compareGuard (comparisonSlots 2 5) .eq (emitTag 1) dispatchThird

def emitAcc (position : Fin 4) (value : Fin 3) (acc : List Bool) :=
  (tagBits (anchorInverse position value)).reverse++acc

def selectedAcc (a x y z w : Nat) (value : Fin 3) (acc : List Bool) :=
  if a=x then emitAcc 0 value acc else if a=y then emitAcc 1 value acc
  else if a=z then emitAcc 2 value acc else if a=w then emitAcc 3 value acc else acc

theorem dispatchFourth_runs (n a w : Nat) (han : a≤n) (hwn : w≤n)
    (reference r : Registers) (h : Good n reference r)
    (ha : reference 2=List.replicate a true) (hw : reference 7=List.replicate w true)
    (value : Fin 3) (rest : List Bool) (hsource : reference 0=tagBits value++rest) :
    dispatchFourth.Runs (26*(n+1)+6) r
      (Result n reference rest (if a=w then emitAcc 3 value (reference 3) else reference 3)) := by
  refine guard_runs n a w 2 7 comparisonSlots_indices.2.2.2.2.2.2 reference r h
    ((h.1 2 (by decide) (by decide) (by decide)).trans ha)
    ((h.1 7 (by decide) (by decide) (by decide)).trans hw) han hwn .eq _ _ 6 _ ?_ ?_
  · intro hf r' hg
    have he : a=w := (compareTerminal_eq _ a w).mp hf
    simpa only [he,ite_true,emitAcc] using emitTag_runs n reference r' hg 3 value rest hsource
  · intro hf r' hg
    have he : a≠w := fun he => hf ((compareTerminal_eq _ a w).mpr he)
    simpa only [he,ite_false] using skipTag_runs n reference r' hg value rest hsource

theorem dispatchThird_runs (n a z w : Nat) (han : a≤n) (hzn : z≤n) (hwn : w≤n)
    (reference r : Registers) (h : Good n reference r)
    (ha : reference 2=List.replicate a true) (hz : reference 6=List.replicate z true)
    (hw : reference 7=List.replicate w true)
    (value : Fin 3) (rest : List Bool) (hsource : reference 0=tagBits value++rest) :
    dispatchThird.Runs (52*(n+1)+6) r
      (Result n reference rest (if a=z then emitAcc 2 value (reference 3)
        else if a=w then emitAcc 3 value (reference 3) else reference 3)) := by
  have hh : dispatchThird.Runs (26*(n+1)+(26*(n+1)+6)) r
      (Result n reference rest (if a=z then emitAcc 2 value (reference 3)
        else if a=w then emitAcc 3 value (reference 3) else reference 3)) := by
    refine guard_runs n a z 2 6 comparisonSlots_indices.2.2.2.2.2.1 reference r h
      ((h.1 2 (by decide) (by decide) (by decide)).trans ha)
      ((h.1 6 (by decide) (by decide) (by decide)).trans hz) han hzn .eq _ _ (26*(n+1)+6) _ ?_ ?_
    · intro hf r' hg
      have he : a=z := (compareTerminal_eq _ a z).mp hf
      have hp := (emitTag_runs n reference r' hg 2 value rest hsource).mono
        (show 6≤26*(n+1)+6 by omega)
      simpa only [he,ite_true,emitAcc] using hp
    · intro hf r' hg
      have he : a≠z := fun he => hf ((compareTerminal_eq _ a z).mpr he)
      simpa only [he,ite_false] using dispatchFourth_runs n a w han hwn reference r' hg ha hw value rest hsource
  simpa only [show 26*(n+1)+(26*(n+1)+6)=52*(n+1)+6 by omega] using hh

theorem dispatchSecond_runs (n a y z w : Nat) (han : a≤n) (hyn : y≤n) (hzn : z≤n) (hwn : w≤n)
    (reference r : Registers) (h : Good n reference r)
    (ha : reference 2=List.replicate a true) (hy : reference 5=List.replicate y true)
    (hz : reference 6=List.replicate z true) (hw : reference 7=List.replicate w true)
    (value : Fin 3) (rest : List Bool) (hsource : reference 0=tagBits value++rest) :
    dispatchSecond.Runs (78*(n+1)+6) r
      (Result n reference rest (if a=y then emitAcc 1 value (reference 3)
        else if a=z then emitAcc 2 value (reference 3)
        else if a=w then emitAcc 3 value (reference 3) else reference 3)) := by
  have hh : dispatchSecond.Runs (26*(n+1)+(52*(n+1)+6)) r
      (Result n reference rest (if a=y then emitAcc 1 value (reference 3)
        else if a=z then emitAcc 2 value (reference 3)
        else if a=w then emitAcc 3 value (reference 3) else reference 3)) := by
    refine guard_runs n a y 2 5 comparisonSlots_indices.2.2.2.2.1 reference r h
      ((h.1 2 (by decide) (by decide) (by decide)).trans ha)
      ((h.1 5 (by decide) (by decide) (by decide)).trans hy) han hyn .eq _ _ (52*(n+1)+6) _ ?_ ?_
    · intro hf r' hg
      have he : a=y := (compareTerminal_eq _ a y).mp hf
      have hp := (emitTag_runs n reference r' hg 1 value rest hsource).mono
        (show 6≤52*(n+1)+6 by omega)
      simpa only [he,ite_true,emitAcc] using hp
    · intro hf r' hg
      have he : a≠y := fun he => hf ((compareTerminal_eq _ a y).mpr he)
      simpa only [he,ite_false] using dispatchThird_runs n a z w han hzn hwn reference r' hg ha hz hw value rest hsource
  simpa only [show 26*(n+1)+(52*(n+1)+6)=78*(n+1)+6 by omega] using hh

theorem anchorDispatch_runs (n a x y z w : Nat) (han : a≤n) (hxn : x≤n)
    (hyn : y≤n) (hzn : z≤n) (hwn : w≤n) (reference r : Registers) (h : Good n reference r)
    (ha : reference 2=List.replicate a true) (hx : reference 4=List.replicate x true)
    (hy : reference 5=List.replicate y true) (hz : reference 6=List.replicate z true)
    (hw : reference 7=List.replicate w true)
    (value : Fin 3) (rest : List Bool) (hsource : reference 0=tagBits value++rest) :
    anchorDispatch.Runs (104*(n+1)+6) r (Result n reference rest (selectedAcc a x y z w value (reference 3))) := by
  have hh : anchorDispatch.Runs (26*(n+1)+(78*(n+1)+6)) r
      (Result n reference rest (selectedAcc a x y z w value (reference 3))) := by
    refine guard_runs n a x 2 4 comparisonSlots_indices.2.2.2.1 reference r h
      ((h.1 2 (by decide) (by decide) (by decide)).trans ha)
      ((h.1 4 (by decide) (by decide) (by decide)).trans hx) han hxn .eq _ _ (78*(n+1)+6) _ ?_ ?_
    · intro hf r' hg
      have he : a=x := (compareTerminal_eq _ a x).mp hf
      have hp := (emitTag_runs n reference r' hg 0 value rest hsource).mono
        (show 6≤78*(n+1)+6 by omega)
      simpa only [selectedAcc,he,ite_true,emitAcc] using hp
    · intro hf r' hg
      have he : a≠x := fun he => hf ((compareTerminal_eq _ a x).mpr he)
      simpa only [selectedAcc,he,ite_false,dispatchSecond,dispatchThird,dispatchFourth] using
        dispatchSecond_runs n a y z w han hyn hzn hwn reference r' hg ha hy hz hw value rest hsource
  simpa only [show 26*(n+1)+(78*(n+1)+6)=104*(n+1)+6 by omega] using hh

end QuartetApprox.AnchorInputMachine
