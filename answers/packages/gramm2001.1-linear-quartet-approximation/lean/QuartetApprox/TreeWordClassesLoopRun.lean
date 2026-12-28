module
public import QuartetApprox.TreeWordClassesLoopBody
@[expose] public section
namespace QuartetApprox.TreeWordClasses
open WordProgram
open TreeWordRelabel (unary)

def rangeProgram {K b : Nat} (l : Layout K b) (slot : Fin 3 → Fin (K+1)) (t : Tree Nat)
    (e : Finset Nat) (sources : List (TreeWordCorrection.EditSource K)) :=
  WordProgram.rangeProgram (leafProgram l t e sources) slot l.current

def rangeClock (b : Nat) (t : Tree Nat) (count n S : Nat) := 3*S+n*(leafClock b t count S+12)+16

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem range_runs {K b : Nat} (l : Layout K b) (h : WellFormed l)
    (slot : Fin 3 → Fin (K+1)) (g : LoopWellFormed l slot)
    (t : Tree Nat) (valid : onLabels b t) (e : Finset Nat) (he : e∈edgeNames t)
    (sources : List (TreeWordCorrection.EditSource K)) (safe : LoopSources l slot sources)
    (edits : List (Nat×Nat)) (bounded : ∀ edit∈edits,edit.2<(edgeNames t).length)
    (n S : Nat) (labels : Fin b → Nat) (ordered : StrictMono labels) (hn : ∀ i,labels i<n)
    (capacity : 5*n≤S) (threeS : 3≤S) (edgeS : (edgeNames t).length≤S) (data : Profile)
    (r : RegisterFile K) (small : WordBound S r) (input : r l.profile=inputCode 3 n data)
    (anchorWords : ∀ i,r (l.anchor i)=unary (labels i)) (one : r l.one=unary 1) (two : r l.two=unary 2)
    (editWords : TreeWordCorrection.SourceWords sources edits r)
    (boundWord : r (slot 0)=unary n) (acc : r l.acc=[]) :
    (rangeProgram l slot t e sources).Runs (rangeClock b t sources.length n S) r (fun out =>
      WordBound S out ∧ out l.acc=(classPrefix (sourceClass n labels t data edits bounded e) n).reverse ∧
      LoopFrame l slot out r ∧ out l.current=unary n ∧ out (slot 1)=[]) := by
  let invariant := LoopInvariant l slot (sourceClass n labels t data edits bounded e) n S r
  have hnS : n≤S := by omega
  have body := loop_body l h slot g t valid e he sources safe edits bounded n S labels ordered hn capacity threeS edgeS data r input anchorWords one two editWords
  obtain ⟨final,inv,index,counter,exec⟩ := rangeProgram_eval (leafProgram l t e sources) slot g.injective l.current
    (g.current_ne 0) (g.current_ne 1) (g.current_ne 2) n (leafClock b t sources.length S) invariant body r boundWord
    (rangeSetup_invariant l h slot g _ n S r small hnS acc)
  have run : (rangeProgram l slot t e sources).Runs
      ((r (slot 1)).length+(r l.current).length+(r (slot 2)).length+n*(leafClock b t sources.length S+12)+16) r
      (fun out => WordBound S out ∧ out l.acc=(classPrefix (sourceClass n labels t data edits bounded e) n).reverse ∧
        LoopFrame l slot out r ∧ out l.current=unary n ∧ out (slot 1)=[]) :=
    ⟨⟨.second .halt,final⟩,exec,inv.1,inv.2.1,inv.2.2.1,index,counter⟩
  have a := small (slot 1)
  have b := small l.current
  have c := small (slot 2)
  exact run.mono (by unfold rangeClock; omega)

end QuartetApprox.TreeWordClasses
