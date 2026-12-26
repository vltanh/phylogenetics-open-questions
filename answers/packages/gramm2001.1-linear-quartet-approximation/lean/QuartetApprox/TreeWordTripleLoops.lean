module
public import QuartetApprox.TreeWordTripleStreamData
public import QuartetApprox.TreeWordScoreLoops
@[expose] public section
namespace QuartetApprox.TreeWordTripleLoops
open WordProgram
open TreeWordRelabel (unary)
open TreeWordScoreGuard (Registers Good Result withIO)
open TreeWordScoreLoops (Setup result_frame result_small)
open TreeWordScoreData (mismatchWord)
open TreeWordTripleStreamData (thirdValues thirdWords secondValues secondWords allValues allWords)
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

def third := rangeProgram TreeWordTripleGuard.program (![19,23,27] : Fin 3 → Fin 32) 3
def second := rangeProgram third (![19,22,26] : Fin 3 → Fin 32) 2
def program := rangeProgram second (![19,21,25] : Fin 3 → Fin 32) 1
def bodyWrites : Finset (Fin 32) := {18,20,29,30,31}
def thirdWrites := streamMutable bodyWrites (![19,23,27] : Fin 3 → Fin 32) 3
def secondWrites := streamMutable thirdWrites (![19,22,26] : Fin 3 → Fin 32) 2
def allWrites := streamMutable secondWrites (![19,21,25] : Fin 3 → Fin 32) 1

theorem writes_safe : Disjoint bodyWrites TreeWordScoreLoops.setupReads ∧
    Disjoint thirdWrites TreeWordScoreLoops.setupReads ∧ Disjoint secondWrites TreeWordScoreLoops.setupReads ∧
    Disjoint allWrites TreeWordScoreLoops.setupReads := by decide

def thirdClock (S : Nat) : Nat := S*(TreeWordTripleGuard.clock S+15)+16

theorem third_runs (n S x y : Nat) (t : Tree Nat) (valid : onLabels n t)
    (nS : n≤ S) (size : (outputCode t).length≤ S) (hxn : x< n) (hyn : y< n)
    (data : Profile) (suffix : List (Fin 3)) (reference : Registers)
    (setup : Setup t reference) (small : StreamSmall S (18 : Fin 32) 20 reference)
    (hn : reference 19=unary n) (hx : reference 1=unary x)
    (hy : reference 2=unary y)
    (source : reference 18=tagStream (thirdValues n x y data++suffix)) :
    third.Runs (thirdClock S) reference
      (StreamPost n S (18 : Fin 32) 20
        (fun w => if TreeWordTripleData.StrictTriple x y w then mismatchWord t data [x,y,w] else [])
        suffix reference thirdWrites 3 23 27) := by
  let slot : Fin 3 → Fin 32 := ![19,23,27]
  let groups := fun w => if TreeWordTripleData.StrictTriple x y w then [data [x,y,w]] else []
  let emits := fun w => if TreeWordTripleData.StrictTriple x y w then mismatchWord t data [x,y,w] else []
  have hgroup : ∀ current : Nat,current< n → ∀ r : Registers,
      StreamFrame (streamMutable bodyWrites slot 3) r reference → StreamSmall S (18 : Fin 32) 20 r →
      r (slot 0)=unary n → r 3=unary current → ∀ tail : List (Fin 3),
      r 18=tagStream (groups current++tail) →
      TreeWordTripleGuard.program.Runs (TreeWordTripleGuard.clock S) r
        (fun final => StreamFrame bodyWrites final r ∧ StreamSmall S (18 : Fin 32) 20 final ∧
          final 18=tagStream tail ∧ final 20=(emits current).reverse++r 20) := by
    intro current hc r hf hs hnCurrent hw tail hsource
    have hpSetup : Setup t r := TreeWordScoreLoops.Setup.frame t reference r thirdWrites setup writes_safe.2.1 hf
    have hpX : r 1=unary x := (hf 1 (by decide)).trans hx
    have hpY : r 2=unary y := (hf 2 (by decide)).trans hy
    have env : TreeWordTripleGuard.Environment n S x y current t r :=
      ⟨valid,size,nS,hxn,hyn,hc,TreeWordScoreLoops.Setup.tree t r hpSetup,hpX,hpY,hw,
        TreeWordScoreLoops.Setup.clean t r hpSetup,TreeWordScoreLoops.Setup.scratch t r hpSetup⟩
    have hg : Good S r r := ⟨by intro j _ _ _; rfl,
      hs 29 (by decide) (by decide),hs 30 (by decide) (by decide),hs 31 (by decide) (by decide)⟩
    have hhead : TreeWordTripleData.StrictTriple x y current → r 18=tagBits (data [x,y,current])++tagStream tail := by
      intro hq
      simpa [groups,hq,tagStream] using hsource
    have hr := TreeWordTripleGuard.triple_runs n S x y current t r r env hg
      (data [x,y,current]) (tagStream tail) hhead
    exact hr.post (by
      intro final hp
      refine ⟨result_frame S r final _ _ hp,result_small S r final _ _ hs hp,?_,?_⟩
      · have hi := hp.1 18 (by decide) (by decide) (by decide)
        by_cases hq : TreeWordTripleData.StrictTriple x y current
        · simpa [withIO,hq] using hi
        · have hsrc : r 18=tagStream tail := by simpa [groups,hq] using hsource
          simpa [withIO,hq,hsrc] using hi
      · have hi := hp.1 20 (by decide) (by decide) (by decide)
        by_cases hq : TreeWordTripleData.StrictTriple x y current
        · by_cases hd : tag t [x,y,current]=data [x,y,current] <;>
            simpa [withIO,hq,TreeWordTripleGuard.scoreAcc,emits,mismatchWord,hd] using hi
        · simpa [withIO,hq,emits] using hi)
  have hr := streamLoop_runs TreeWordTripleGuard.program (18 : Fin 32) 20 slot (by decide) 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) bodyWrites (by decide) (by decide) (by decide) (by decide)
    n S (TreeWordTripleGuard.clock S) nS groups emits suffix reference hn small (by
      simpa [groups,AnchorInputMachine.groupValues,thirdValues] using source) hgroup
  simpa only [third,thirdClock,thirdWrites,slot,emits,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] using hr

def secondClock (S : Nat) : Nat := S*(thirdClock S+15)+16

theorem second_runs (n S x : Nat) (t : Tree Nat) (valid : onLabels n t)
    (nS : n≤ S) (size : (outputCode t).length≤ S) (hxn : x< n)
    (data : Profile) (suffix : List (Fin 3)) (reference : Registers)
    (setup : Setup t reference) (small : StreamSmall S (18 : Fin 32) 20 reference)
    (hn : reference 19=unary n) (hx : reference 1=unary x)
    (source : reference 18=tagStream (secondValues n x data++suffix)) :
    second.Runs (secondClock S) reference
      (StreamPost n S (18 : Fin 32) 20 (fun cursor => thirdWords n x cursor t data)
        suffix reference secondWrites 2 22 26) := by
  let slot : Fin 3 → Fin 32 := ![19,22,26]
  let groups := fun cursor => thirdValues n x cursor data
  let emits := fun cursor => thirdWords n x cursor t data
  have hgroup : ∀ current : Nat,current< n → ∀ r : Registers,
      StreamFrame (streamMutable thirdWrites slot 2) r reference → StreamSmall S (18 : Fin 32) 20 r →
      r (slot 0)=unary n → r 2=unary current → ∀ tail : List (Fin 3),
      r 18=tagStream (groups current++tail) →
      third.Runs (thirdClock S) r
        (fun final => StreamFrame thirdWrites final r ∧ StreamSmall S (18 : Fin 32) 20 final ∧
          final 18=tagStream tail ∧ final 20=(emits current).reverse++r 20) := by
    intro current hc r hf hs hnCurrent hcurrent tail hsource
    have hpSetup : Setup t r := TreeWordScoreLoops.Setup.frame t reference r secondWrites setup writes_safe.2.2.1 hf
    have hpX : r 1=unary x := (hf 1 (by decide)).trans hx
    have hr := third_runs n S x current t valid nS size hxn hc data tail r hpSetup hs hnCurrent hpX hcurrent hsource
    exact hr.post (fun final hp => ⟨hp.1,hp.2.1,hp.2.2.1,by
      simpa only [emits,thirdWords] using hp.2.2.2.1⟩)
  have hr := streamLoop_runs third (18 : Fin 32) 20 slot (by decide) 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) thirdWrites (by decide) (by decide) (by decide) (by decide)
    n S (thirdClock S) nS groups emits suffix reference hn small (by
      simpa [groups,AnchorInputMachine.groupValues,secondValues] using source) hgroup
  simpa only [second,secondClock,secondWrites,slot,emits,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] using hr

def allClock (S : Nat) : Nat := S*(secondClock S+15)+16

theorem all_runs (n S : Nat) (t : Tree Nat) (valid : onLabels n t)
    (nS : n≤ S) (size : (outputCode t).length≤ S)
    (data : Profile) (suffix : List (Fin 3)) (reference : Registers)
    (setup : Setup t reference) (small : StreamSmall S (18 : Fin 32) 20 reference)
    (hn : reference 19=unary n)
    (source : reference 18=tagStream (allValues n data++suffix)) :
    program.Runs (allClock S) reference
      (StreamPost n S (18 : Fin 32) 20 (fun cursor => secondWords n cursor t data)
        suffix reference allWrites 1 21 25) := by
  let slot : Fin 3 → Fin 32 := ![19,21,25]
  let groups := fun cursor => secondValues n cursor data
  let emits := fun cursor => secondWords n cursor t data
  have hgroup : ∀ current : Nat,current< n → ∀ r : Registers,
      StreamFrame (streamMutable secondWrites slot 1) r reference → StreamSmall S (18 : Fin 32) 20 r →
      r (slot 0)=unary n → r 1=unary current → ∀ tail : List (Fin 3),
      r 18=tagStream (groups current++tail) →
      second.Runs (secondClock S) r
        (fun final => StreamFrame secondWrites final r ∧ StreamSmall S (18 : Fin 32) 20 final ∧
          final 18=tagStream tail ∧ final 20=(emits current).reverse++r 20) := by
    intro current hc r hf hs hnCurrent hcurrent tail hsource
    have hpSetup : Setup t r := TreeWordScoreLoops.Setup.frame t reference r allWrites setup writes_safe.2.2.2 hf

    have hr := second_runs n S current t valid nS size hc data tail r hpSetup hs hnCurrent hcurrent hsource
    exact hr.post (fun final hp => ⟨hp.1,hp.2.1,hp.2.2.1,by
      simpa only [emits,secondWords] using hp.2.2.2.1⟩)
  have hr := streamLoop_runs second (18 : Fin 32) 20 slot (by decide) 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) secondWrites (by decide) (by decide) (by decide) (by decide)
    n S (secondClock S) nS groups emits suffix reference hn small (by
      simpa [groups,AnchorInputMachine.groupValues,allValues] using source) hgroup
  simpa only [program,allClock,allWrites,slot,emits,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] using hr

/-- The three concrete range loops compute the exact original rooted score
from the literal ordered profile stream, as unary true bits. -/
theorem score_runs (n S : Nat) (t : Tree Nat) (valid : onLabels n t)
    (nS : n≤ S) (size : (outputCode t).length≤ S) (data : Profile) (reference : Registers)
    (setup : Setup t reference) (small : StreamSmall S (18 : Fin 32) 20 reference)
    (hn : reference 19=unary n)
    (source : reference 18=tagStream ((choose 3 (List.range n)).map data)) :
    program.Runs (allClock S) reference
      (fun final => StreamFrame allWrites final reference ∧ StreamSmall S (18 : Fin 32) 20 final ∧
        Setup t final ∧ final 18=[] ∧ final 20=unary (score 3 n data t)++reference 20) := by
  have hsource : reference 18=tagStream (allValues n data++[]) := by
    simpa only [TreeWordTripleStreamData.allValues_order,List.append_nil] using source
  have hr := all_runs n S t valid nS size data [] reference setup small hn hsource
  exact hr.post (by
    intro final hp
    refine ⟨hp.1,hp.2.1,TreeWordScoreLoops.Setup.frame t reference final allWrites setup writes_safe.2.2.2 hp.1,?_,?_⟩
    · simpa [tagStream] using hp.2.2.1
    · have hacc : final 20=(allWords n t data).reverse++reference 20 := hp.2.2.2.1
      simpa only [TreeWordTripleStreamData.scoreWord_reverse] using hacc)

theorem allClock_polynomial (S : Nat) : allClock S≤ 2400*(S+1)^6 := by
  dsimp only [allClock,secondClock,thirdClock,TreeWordTripleGuard.clock]
  nlinarith [Nat.zero_le (S^2),Nat.zero_le (S^3),Nat.zero_le (S^4),Nat.zero_le (S^5),Nat.zero_le (S^6),Nat.zero_le (S^7)]

end QuartetApprox.TreeWordTripleLoops
