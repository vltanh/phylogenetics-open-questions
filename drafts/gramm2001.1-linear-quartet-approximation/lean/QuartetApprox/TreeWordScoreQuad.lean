module
public import QuartetApprox.TreeWordScoreGuard
@[expose] public section
namespace QuartetApprox.TreeWordScoreQuad
open WordProgram TreeWordScoreGuard
open TreeWordRelabel (unary)
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

structure Environment (n S x y z w : Nat) (t : Tree Nat) (reference : Registers) : Prop where
  valid : onLabels n t
  size : (outputCode t).length≤ S
  nS : n≤ S
  xbound : x< n
  ybound : y< n
  zbound : z< n
  wbound : w< n
  treeCode : reference 15=outputCode t
  xcode : reference 1=unary x
  ycode : reference 2=unary y
  zcode : reference 3=unary z
  wcode : reference 17=unary w
  clean : ∀ j : Fin 32,4≤ j.val → j.val≤ 11 → reference j=[]
  scratch : ∀ j : Fin 32,j=0 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=16 → reference j=[]

def third := compareGuard (comparisonSlots 3 17) .lt TreeWordScoreBody.program (haltProgram 31)
def second := compareGuard (comparisonSlots 2 3) .lt third (haltProgram 31)
def program := compareGuard (comparisonSlots 1 2) .lt second (haltProgram 31)

def scoreAcc (t : Tree Nat) (x y z w : Nat) (value : Fin 3) (acc : List Bool) : List Bool :=
  if quartetTag t x y z w != value then true::acc else acc

theorem bodyClock_positive (S : Nat) : 1≤ TreeWordScoreBody.clock S := by
  have hp : 0< (S+1)^3 := by positivity
  unfold TreeWordScoreBody.clock
  omega

theorem third_runs (n S x y z w : Nat) (t : Tree Nat) (reference r : Registers)
    (env : Environment n S x y z w t reference) (h : Good S reference r)
    (hxy : x< y) (hyz : y< z) (value : Fin 3) (tail : List Bool)
    (source : z< w → reference 18=tagBits value++tail) :
    third.Runs (26*(S+1)+TreeWordScoreBody.clock S) r
      (Result S reference (if z< w then tail else reference 18)
        (if z< w then scoreAcc t x y z w value (reference 20) else reference 20)) := by
  refine guard_runs S z w 3 17 comparisonSlots_indices.2.2 reference r h
    ((h.1 3 (by decide) (by decide) (by decide)).trans env.zcode)
    ((h.1 17 (by decide) (by decide) (by decide)).trans env.wcode)
    ((Nat.le_of_lt env.zbound).trans env.nS) ((Nat.le_of_lt env.wbound).trans env.nS)
    .lt _ _ (TreeWordScoreBody.clock S) _ ?_ ?_
  · intro hf r' hg
    have hl : z< w := (compareTerminal_lt _ z w).mp hf
    simpa only [hl,ite_true,scoreAcc] using score_runs n S x y z w t env.valid env.size env.nS
      env.xbound env.ybound env.zbound env.wbound ⟨hxy,hyz,hl⟩ reference r' hg env.treeCode
      env.xcode env.ycode env.zcode env.wcode env.clean env.scratch value tail (source hl)
  · intro hf r' hg
    have hl : ¬z< w := fun hl => hf ((compareTerminal_lt _ z w).mpr hl)
    simpa only [hl,ite_false] using halt_runs S reference r' hg (TreeWordScoreBody.clock S) (bodyClock_positive S)

theorem second_runs (n S x y z w : Nat) (t : Tree Nat) (reference r : Registers)
    (env : Environment n S x y z w t reference) (h : Good S reference r)
    (hxy : x< y) (value : Fin 3) (tail : List Bool)
    (source : y< z ∧ z< w → reference 18=tagBits value++tail) :
    second.Runs (52*(S+1)+TreeWordScoreBody.clock S) r
      (Result S reference (if y< z ∧ z< w then tail else reference 18)
        (if y< z ∧ z< w then scoreAcc t x y z w value (reference 20) else reference 20)) := by
  have hh : second.Runs (26*(S+1)+(26*(S+1)+TreeWordScoreBody.clock S)) r
      (Result S reference (if y< z ∧ z< w then tail else reference 18)
        (if y< z ∧ z< w then scoreAcc t x y z w value (reference 20) else reference 20)) := by
    refine guard_runs S y z 2 3 comparisonSlots_indices.2.1 reference r h
      ((h.1 2 (by decide) (by decide) (by decide)).trans env.ycode)
      ((h.1 3 (by decide) (by decide) (by decide)).trans env.zcode)
      ((Nat.le_of_lt env.ybound).trans env.nS) ((Nat.le_of_lt env.zbound).trans env.nS)
      .lt _ _ (26*(S+1)+TreeWordScoreBody.clock S) _ ?_ ?_
    · intro hf r' hg
      have hl : y< z := (compareTerminal_lt _ y z).mp hf
      have hp := third_runs n S x y z w t reference r' env hg hxy hl value tail
        (fun hlast => source ⟨hl,hlast⟩)
      simpa only [hl,true_and] using hp
    · intro hf r' hg
      have hl : ¬y< z := fun hl => hf ((compareTerminal_lt _ y z).mpr hl)
      simpa only [hl,false_and,ite_false] using halt_runs S reference r' hg
        (26*(S+1)+TreeWordScoreBody.clock S) (by have := bodyClock_positive S; omega)
  simpa only [show 26*(S+1)+(26*(S+1)+TreeWordScoreBody.clock S)=52*(S+1)+TreeWordScoreBody.clock S by omega] using hh

def clock (S : Nat) : Nat := 11000*(S+1)^3

theorem quad_runs (n S x y z w : Nat) (t : Tree Nat) (reference r : Registers)
    (env : Environment n S x y z w t reference) (h : Good S reference r)
    (value : Fin 3) (tail : List Bool)
    (source : AnchorInputMachine.StrictQuad x y z w → reference 18=tagBits value++tail) :
    program.Runs (clock S) r
      (Result S reference (if AnchorInputMachine.StrictQuad x y z w then tail else reference 18)
        (if AnchorInputMachine.StrictQuad x y z w then scoreAcc t x y z w value (reference 20) else reference 20)) := by
  have hh : program.Runs (26*(S+1)+(52*(S+1)+TreeWordScoreBody.clock S)) r
      (Result S reference (if AnchorInputMachine.StrictQuad x y z w then tail else reference 18)
        (if AnchorInputMachine.StrictQuad x y z w then scoreAcc t x y z w value (reference 20) else reference 20)) := by
    refine guard_runs S x y 1 2 comparisonSlots_indices.1 reference r h
      ((h.1 1 (by decide) (by decide) (by decide)).trans env.xcode)
      ((h.1 2 (by decide) (by decide) (by decide)).trans env.ycode)
      ((Nat.le_of_lt env.xbound).trans env.nS) ((Nat.le_of_lt env.ybound).trans env.nS)
      .lt _ _ (52*(S+1)+TreeWordScoreBody.clock S) _ ?_ ?_
    · intro hf r' hg
      have hl : x< y := (compareTerminal_lt _ x y).mp hf
      have hp := second_runs n S x y z w t reference r' env hg hl value tail
        (fun hlast => source ⟨hl,hlast⟩)
      simpa only [AnchorInputMachine.StrictQuad,hl,true_and,second,third] using hp
    · intro hf r' hg
      have hl : ¬x< y := fun hl => hf ((compareTerminal_lt _ x y).mpr hl)
      simpa only [AnchorInputMachine.StrictQuad,hl,false_and,ite_false] using halt_runs S reference r' hg
        (52*(S+1)+TreeWordScoreBody.clock S) (by have := bodyClock_positive S; omega)
  exact hh.mono (by
    dsimp only [clock,TreeWordScoreBody.clock]
    have hpower : S+1≤ (S+1)^3 := by nlinarith [Nat.zero_le (S*S)]
    nlinarith)

end QuartetApprox.TreeWordScoreQuad
