module
public import QuartetApprox.MachineAnchorDispatch
@[expose] public section
namespace QuartetApprox.AnchorInputMachine
open WordProgram

def strictThird := compareGuard (comparisonSlots 6 7) .lt anchorDispatch (haltProgram 19)
def strictSecond := compareGuard (comparisonSlots 5 6) .lt strictThird (haltProgram 19)

def StrictQuad (x y z w : Nat) : Prop := x<y ∧ y<z ∧ z<w
instance (x y z w : Nat) : Decidable (StrictQuad x y z w) := inferInstanceAs (Decidable (x<y ∧ y<z ∧ z<w))

theorem strictThird_runs (n a x y z w : Nat) (han : a≤n) (hxn : x≤n)
    (hyn : y≤n) (hzn : z≤n) (hwn : w≤n) (reference r : Registers) (h : Good n reference r)
    (ha : reference 2=List.replicate a true) (hx : reference 4=List.replicate x true)
    (hy : reference 5=List.replicate y true) (hz : reference 6=List.replicate z true)
    (hw : reference 7=List.replicate w true) (value : Fin 3) (rest : List Bool)
    (hsource : z<w → reference 0=tagBits value++rest) :
    strictThird.Runs (130*(n+1)+6) r
      (Result n reference (if z<w then rest else reference 0)
        (if z<w then selectedAcc a x y z w value (reference 3) else reference 3)) := by
  have hh : strictThird.Runs (26*(n+1)+(104*(n+1)+6)) r
      (Result n reference (if z<w then rest else reference 0)
        (if z<w then selectedAcc a x y z w value (reference 3) else reference 3)) := by
    refine guard_runs n z w 6 7 comparisonSlots_indices.2.2.1 reference r h
      ((h.1 6 (by decide) (by decide) (by decide)).trans hz)
      ((h.1 7 (by decide) (by decide) (by decide)).trans hw) hzn hwn .lt _ _ (104*(n+1)+6) _ ?_ ?_
    · intro hf r' hg
      have hl : z<w := (compareTerminal_lt _ z w).mp hf
      simpa only [hl,ite_true] using anchorDispatch_runs n a x y z w han hxn hyn hzn hwn
        reference r' hg ha hx hy hz hw value rest (hsource hl)
    · intro hf r' hg
      have hl : ¬z<w := fun hl => hf ((compareTerminal_lt _ z w).mpr hl)
      simpa only [hl,ite_false] using halt_runs n reference r' hg (104*(n+1)+6) (by omega)
  simpa only [show 26*(n+1)+(104*(n+1)+6)=130*(n+1)+6 by omega] using hh

theorem strictSecond_runs (n a x y z w : Nat) (han : a≤n) (hxn : x≤n)
    (hyn : y≤n) (hzn : z≤n) (hwn : w≤n) (reference r : Registers) (h : Good n reference r)
    (ha : reference 2=List.replicate a true) (hx : reference 4=List.replicate x true)
    (hy : reference 5=List.replicate y true) (hz : reference 6=List.replicate z true)
    (hw : reference 7=List.replicate w true) (value : Fin 3) (rest : List Bool)
    (hsource : y<z ∧ z<w → reference 0=tagBits value++rest) :
    strictSecond.Runs (156*(n+1)+6) r
      (Result n reference (if y<z ∧ z<w then rest else reference 0)
        (if y<z ∧ z<w then selectedAcc a x y z w value (reference 3) else reference 3)) := by
  have hh : strictSecond.Runs (26*(n+1)+(130*(n+1)+6)) r
      (Result n reference (if y<z ∧ z<w then rest else reference 0)
        (if y<z ∧ z<w then selectedAcc a x y z w value (reference 3) else reference 3)) := by
    refine guard_runs n y z 5 6 comparisonSlots_indices.2.1 reference r h
      ((h.1 5 (by decide) (by decide) (by decide)).trans hy)
      ((h.1 6 (by decide) (by decide) (by decide)).trans hz) hyn hzn .lt _ _ (130*(n+1)+6) _ ?_ ?_
    · intro hf r' hg
      have hl : y<z := (compareTerminal_lt _ y z).mp hf
      have hp := strictThird_runs n a x y z w han hxn hyn hzn hwn reference r' hg
        ha hx hy hz hw value rest (fun hlast => hsource ⟨hl,hlast⟩)
      simpa only [hl,true_and] using hp
    · intro hf r' hg
      have hl : ¬y<z := fun hl => hf ((compareTerminal_lt _ y z).mpr hl)
      simpa only [hl,false_and,ite_false] using halt_runs n reference r' hg (130*(n+1)+6) (by omega)
  simpa only [show 26*(n+1)+(130*(n+1)+6)=156*(n+1)+6 by omega] using hh

/-- One actual quadruple-loop body. Increasing tuples consume exactly one
literal tag; other tuples leave the stream unchanged. The accumulated tag
is the checked anchor decoder, with an explicit linear word-step clock. -/
theorem quadBody_runs (n a x y z w : Nat) (han : a≤n) (hxn : x≤n)
    (hyn : y≤n) (hzn : z≤n) (hwn : w≤n) (reference r : Registers) (h : Good n reference r)
    (ha : reference 2=List.replicate a true) (hx : reference 4=List.replicate x true)
    (hy : reference 5=List.replicate y true) (hz : reference 6=List.replicate z true)
    (hw : reference 7=List.replicate w true) (value : Fin 3) (rest : List Bool)
    (hsource : StrictQuad x y z w → reference 0=tagBits value++rest) :
    quadBody.Runs (200*(n+1)) r
      (Result n reference (if StrictQuad x y z w then rest else reference 0)
        (if StrictQuad x y z w then selectedAcc a x y z w value (reference 3) else reference 3)) := by
  have hh : quadBody.Runs (26*(n+1)+(156*(n+1)+6)) r
      (Result n reference (if StrictQuad x y z w then rest else reference 0)
        (if StrictQuad x y z w then selectedAcc a x y z w value (reference 3) else reference 3)) := by
    refine guard_runs n x y 4 5 comparisonSlots_indices.1 reference r h
      ((h.1 4 (by decide) (by decide) (by decide)).trans hx)
      ((h.1 5 (by decide) (by decide) (by decide)).trans hy) hxn hyn .lt _ _ (156*(n+1)+6) _ ?_ ?_
    · intro hf r' hg
      have hl : x<y := (compareTerminal_lt _ x y).mp hf
      have hp := strictSecond_runs n a x y z w han hxn hyn hzn hwn reference r' hg
        ha hx hy hz hw value rest (fun hlast => hsource ⟨hl,hlast⟩)
      simpa only [StrictQuad,hl,true_and,strictSecond,strictThird] using hp
    · intro hf r' hg
      have hl : ¬x<y := fun hl => hf ((compareTerminal_lt _ x y).mpr hl)
      simpa only [StrictQuad,hl,false_and,ite_false] using halt_runs n reference r' hg (156*(n+1)+6) (by omega)
  exact hh.mono (by omega)

end QuartetApprox.AnchorInputMachine
