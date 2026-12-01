module
public import QuartetApprox.TreeWordTripleBody
@[expose] public section
namespace QuartetApprox.TreeWordTripleGuard
open WordProgram TreeWordScoreGuard
open TreeWordRelabel (unary)
open TreeWordTripleData (StrictTriple)
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

structure Environment (n S x y z : Nat) (t : Tree Nat) (reference : Registers) : Prop where
  valid : onLabels n t
  size : (outputCode t).length≤ S
  nS : n≤ S
  xbound : x< n
  ybound : y< n
  zbound : z< n
  treeCode : reference 15=outputCode t
  xcode : reference 1=unary x
  ycode : reference 2=unary y
  zcode : reference 3=unary z
  clean : ∀ j : Fin 32,4≤ j.val → j.val≤ 11 → reference j=[]
  scratch : ∀ j : Fin 32,j=0 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=16 → reference j=[]

def inner := compareGuard (comparisonSlots 2 3) .lt TreeWordTripleBody.program (haltProgram 31)
def program := compareGuard (comparisonSlots 1 2) .lt inner (haltProgram 31)
def scoreAcc (t : Tree Nat) (x y z : Nat) (value : Fin 3) (acc : List Bool) : List Bool :=
  if tag t [x,y,z] != value then true::acc else acc

theorem score_runs (n S x y z : Nat) (t : Tree Nat) (reference r : Registers)
    (env : Environment n S x y z t reference) (h : Good S reference r)
    (strict : StrictTriple x y z) (value : Fin 3) (tail : List Bool)
    (source : reference 18=tagBits value++tail) :
    TreeWordTripleBody.program.Runs (TreeWordTripleBody.clock S) r
      (Result S reference tail (scoreAcc t x y z value (reference 20))) := by
  have hframe (j : Fin 32) (hj : j.val<29) : r j=reference j :=
    h.1 j (by intro he; subst j; simp at hj) (by intro he; subst j; simp at hj)
      (by intro he; subst j; simp at hj)
  have he := TreeWordTripleBody.eval_score n S x y z t env.valid env.xbound env.ybound env.zbound strict
    value tail r ((hframe 15 (by decide)).trans env.treeCode) env.size env.nS
    ((hframe 1 (by decide)).trans env.xcode) ((hframe 2 (by decide)).trans env.ycode)
    ((hframe 3 (by decide)).trans env.zcode) (by
      intro j hj4 hj11
      exact (hframe j (by omega)).trans (env.clean j hj4 hj11)) (by
      intro j hj
      have hlt : j.val<29 := by
        rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hframe j hlt).trans (env.scratch j hj)) ((hframe 18 (by decide)).trans source)
  have hcounter := hframe 20 (by decide)
  have hfinal : TreeWordScoreBody.resultRegisters (tag t [x,y,z] != value) tail r=
      withIO r tail (scoreAcc t x y z value (reference 20)) := by
    cases hd : (tag t [x,y,z] != value) <;>
      simp [TreeWordScoreBody.resultRegisters,withIO,scoreAcc,hd,hcounter,Function.update]
  rw [hfinal] at he
  exact ⟨_,he,withIO_good S reference r _ _ h⟩

theorem bodyClock_positive (S : Nat) : 1≤ TreeWordTripleBody.clock S := by
  have hp : 0< (S+1)^3 := by positivity
  unfold TreeWordTripleBody.clock
  omega

theorem inner_runs (n S x y z : Nat) (t : Tree Nat) (reference r : Registers)
    (env : Environment n S x y z t reference) (h : Good S reference r) (hxy : x< y)
    (value : Fin 3) (tail : List Bool) (source : y< z → reference 18=tagBits value++tail) :
    inner.Runs (26*(S+1)+TreeWordTripleBody.clock S) r
      (Result S reference (if y< z then tail else reference 18)
        (if y< z then scoreAcc t x y z value (reference 20) else reference 20)) := by
  refine guard_runs S y z 2 3 comparisonSlots_indices.2.1 reference r h
    ((h.1 2 (by decide) (by decide) (by decide)).trans env.ycode)
    ((h.1 3 (by decide) (by decide) (by decide)).trans env.zcode)
    ((Nat.le_of_lt env.ybound).trans env.nS) ((Nat.le_of_lt env.zbound).trans env.nS)
    .lt _ _ (TreeWordTripleBody.clock S) _ ?_ ?_
  · intro hf r' hg
    have hl : y< z := (compareTerminal_lt _ y z).mp hf
    simpa only [hl,ite_true] using score_runs n S x y z t reference r' env hg ⟨hxy,hl⟩ value tail (source hl)
  · intro hf r' hg
    have hl : ¬y< z := fun hl => hf ((compareTerminal_lt _ y z).mpr hl)
    simpa only [hl,ite_false] using halt_runs S reference r' hg (TreeWordTripleBody.clock S) (bodyClock_positive S)

def clock (S : Nat) : Nat := 2200*(S+1)^3

theorem triple_runs (n S x y z : Nat) (t : Tree Nat) (reference r : Registers)
    (env : Environment n S x y z t reference) (h : Good S reference r)
    (value : Fin 3) (tail : List Bool) (source : StrictTriple x y z → reference 18=tagBits value++tail) :
    program.Runs (clock S) r
      (Result S reference (if StrictTriple x y z then tail else reference 18)
        (if StrictTriple x y z then scoreAcc t x y z value (reference 20) else reference 20)) := by
  have hh : program.Runs (26*(S+1)+(26*(S+1)+TreeWordTripleBody.clock S)) r
      (Result S reference (if StrictTriple x y z then tail else reference 18)
        (if StrictTriple x y z then scoreAcc t x y z value (reference 20) else reference 20)) := by
    refine guard_runs S x y 1 2 comparisonSlots_indices.1 reference r h
      ((h.1 1 (by decide) (by decide) (by decide)).trans env.xcode)
      ((h.1 2 (by decide) (by decide) (by decide)).trans env.ycode)
      ((Nat.le_of_lt env.xbound).trans env.nS) ((Nat.le_of_lt env.ybound).trans env.nS)
      .lt _ _ (26*(S+1)+TreeWordTripleBody.clock S) _ ?_ ?_
    · intro hf r' hg
      have hl : x< y := (compareTerminal_lt _ x y).mp hf
      have hp := inner_runs n S x y z t reference r' env hg hl value tail (fun last => source ⟨hl,last⟩)
      simpa only [StrictTriple,hl,true_and,inner] using hp
    · intro hf r' hg
      have hl : ¬x< y := fun hl => hf ((compareTerminal_lt _ x y).mpr hl)
      simpa only [StrictTriple,hl,false_and,ite_false] using halt_runs S reference r' hg
        (26*(S+1)+TreeWordTripleBody.clock S) (by have := bodyClock_positive S; omega)
  exact hh.mono (by
    dsimp only [clock,TreeWordTripleBody.clock]
    have hp : S+1≤ (S+1)^3 := by nlinarith [Nat.zero_le (S*S)]
    nlinarith)

end QuartetApprox.TreeWordTripleGuard
