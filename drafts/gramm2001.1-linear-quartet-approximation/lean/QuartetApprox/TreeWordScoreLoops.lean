module
public import QuartetApprox.TreeWordScoreData
public import QuartetApprox.MachineWordStreamLoop
@[expose] public section
namespace QuartetApprox.TreeWordScoreLoops
open WordProgram
open TreeWordRelabel (unary)
open TreeWordScoreGuard (Registers Good Result withIO)
open TreeWordScoreData (mismatchWord fourthValues fourthWords thirdValues thirdWords secondValues secondWords allValues allWords)
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

def fourth := rangeProgram TreeWordScoreQuad.program (![19,24,28] : Fin 3 → Fin 32) 17
def third := rangeProgram fourth (![19,23,27] : Fin 3 → Fin 32) 3
def second := rangeProgram third (![19,22,26] : Fin 3 → Fin 32) 2
def program := rangeProgram second (![19,21,25] : Fin 3 → Fin 32) 1

def bodyWrites : Finset (Fin 32) := {18,20,29,30,31}
def fourthWrites := streamMutable bodyWrites (![19,24,28] : Fin 3 → Fin 32) 17
def thirdWrites := streamMutable fourthWrites (![19,23,27] : Fin 3 → Fin 32) 3
def secondWrites := streamMutable thirdWrites (![19,22,26] : Fin 3 → Fin 32) 2
def allWrites := streamMutable secondWrites (![19,21,25] : Fin 3 → Fin 32) 1

def setupReads : Finset (Fin 32) := Finset.univ.filter (fun j => j=0 ∨ 4≤ j.val ∧ j.val≤ 16)
def setupWord (t : Tree Nat) (j : Fin 32) : List Bool := if j=15 then outputCode t else []
def Setup (t : Tree Nat) (r : Registers) : Prop := ∀ j∈setupReads,r j=setupWord t j

theorem Setup.frame (t : Tree Nat) (reference r : Registers) (W : Finset (Fin 32))
    (h : Setup t reference) (apart : Disjoint W setupReads) (hf : StreamFrame W r reference) : Setup t r := by
  intro j hj
  have hjW : j∉W := fun hjW => Finset.disjoint_left.mp apart hjW hj
  exact (hf j hjW).trans (h j hj)

theorem Setup.tree (t : Tree Nat) (r : Registers) (h : Setup t r) : r 15=outputCode t := by
  simpa [setupWord] using h 15 (by decide)

theorem Setup.clean (t : Tree Nat) (r : Registers) (h : Setup t r) :
    ∀ j : Fin 32,4≤ j.val → j.val≤ 11 → r j=[] := by
  intro j hj4 hj11
  have hj : j∈setupReads := by simp only [setupReads,Finset.mem_filter,Finset.mem_univ,true_and]; right; omega
  have hn : j≠15 := by intro he; subst j; simp at hj11
  simpa [setupWord,hn] using h j hj

theorem Setup.scratch (t : Tree Nat) (r : Registers) (h : Setup t r) :
    ∀ j : Fin 32,j=0 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=16 → r j=[] := by
  intro j hj
  have hjRead : j∈setupReads := by
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
  have hn : j≠15 := by
    intro he
    subst j
    exact (by decide : ¬((15 : Fin 32)=0 ∨ (15 : Fin 32)=12 ∨ (15 : Fin 32)=13 ∨
      (15 : Fin 32)=14 ∨ (15 : Fin 32)=16)) hj
  simpa only [setupWord,hn,ite_false] using h j hjRead

theorem writes_safe : Disjoint bodyWrites setupReads ∧ Disjoint fourthWrites setupReads ∧
    Disjoint thirdWrites setupReads ∧ Disjoint secondWrites setupReads ∧ Disjoint allWrites setupReads := by decide

theorem result_frame (S : Nat) (reference r : Registers) (source acc : List Bool)
    (h : Result S reference source acc r) : StreamFrame bodyWrites r reference := by
  intro j hj
  have hh : j≠18 ∧ j≠20 ∧ j≠29 ∧ j≠30 ∧ j≠31 := by
    simpa only [bodyWrites,Finset.mem_insert,Finset.mem_singleton,not_or] using hj
  simpa only [withIO,Function.update_of_ne hh.1,Function.update_of_ne hh.2.1] using
    h.1 j hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2

theorem result_small (S : Nat) (reference r : Registers) (source acc : List Bool)
    (hsmall : StreamSmall S (18 : Fin 32) 20 reference) (h : Result S reference source acc r) :
    StreamSmall S (18 : Fin 32) 20 r := by
  intro j h18 h20
  by_cases h29 : j=29
  · subst j; exact h.2.1
  by_cases h30 : j=30
  · subst j; exact h.2.2.1
  by_cases h31 : j=31
  · subst j; exact h.2.2.2
  have he : r j=reference j := by
    simpa only [withIO,Function.update_of_ne h18,Function.update_of_ne h20] using h.1 j h29 h30 h31
  simpa only [he] using hsmall j h18 h20

def fourthClock (S : Nat) : Nat := S*(TreeWordScoreQuad.clock S+15)+16

theorem fourth_runs (n S x y z : Nat) (t : Tree Nat) (valid : onLabels n t)
    (nS : n≤ S) (size : (outputCode t).length≤ S) (hxn : x< n) (hyn : y< n) (hzn : z< n)
    (data : Profile) (suffix : List (Fin 3)) (reference : Registers)
    (setup : Setup t reference) (small : StreamSmall S (18 : Fin 32) 20 reference)
    (hn : reference 19=unary n) (hx : reference 1=unary x)
    (hy : reference 2=unary y) (hz : reference 3=unary z)
    (source : reference 18=tagStream (fourthValues n x y z data++suffix)) :
    fourth.Runs (fourthClock S) reference
      (StreamPost n S (18 : Fin 32) 20
        (fun w => if AnchorInputMachine.StrictQuad x y z w then mismatchWord t data [x,y,z,w] else [])
        suffix reference fourthWrites 17 24 28) := by
  let slot : Fin 3 → Fin 32 := ![19,24,28]
  let groups := fun w => if AnchorInputMachine.StrictQuad x y z w then [data [x,y,z,w]] else []
  let emits := fun w => if AnchorInputMachine.StrictQuad x y z w then mismatchWord t data [x,y,z,w] else []
  have hgroup : ∀ current : Nat,current< n → ∀ r : Registers,
      StreamFrame (streamMutable bodyWrites slot 17) r reference → StreamSmall S (18 : Fin 32) 20 r →
      r (slot 0)=unary n → r 17=unary current → ∀ tail : List (Fin 3),
      r 18=tagStream (groups current++tail) →
      TreeWordScoreQuad.program.Runs (TreeWordScoreQuad.clock S) r
        (fun final => StreamFrame bodyWrites final r ∧ StreamSmall S (18 : Fin 32) 20 final ∧
          final 18=tagStream tail ∧ final 20=(emits current).reverse++r 20) := by
    intro current hc r hf hs hnCurrent hw tail hsource
    have hpSetup : Setup t r := Setup.frame t reference r fourthWrites setup writes_safe.2.1 hf
    have hpX : r 1=unary x := (hf 1 (by decide)).trans hx
    have hpY : r 2=unary y := (hf 2 (by decide)).trans hy
    have hpZ : r 3=unary z := (hf 3 (by decide)).trans hz
    have env : TreeWordScoreQuad.Environment n S x y z current t r :=
      ⟨valid,size,nS,hxn,hyn,hzn,hc,Setup.tree t r hpSetup,hpX,hpY,hpZ,hw,
        Setup.clean t r hpSetup,Setup.scratch t r hpSetup⟩
    have hg : Good S r r := ⟨by intro j _ _ _; rfl,
      hs 29 (by decide) (by decide),hs 30 (by decide) (by decide),hs 31 (by decide) (by decide)⟩
    have hhead : AnchorInputMachine.StrictQuad x y z current → r 18=tagBits (data [x,y,z,current])++tagStream tail := by
      intro hq
      simpa [groups,hq,tagStream] using hsource
    have hr := TreeWordScoreQuad.quad_runs n S x y z current t r r env hg
      (data [x,y,z,current]) (tagStream tail) hhead
    exact hr.post (by
      intro final hp
      refine ⟨result_frame S r final _ _ hp,result_small S r final _ _ hs hp,?_,?_⟩
      · have hi := hp.1 18 (by decide) (by decide) (by decide)
        by_cases hq : AnchorInputMachine.StrictQuad x y z current
        · simpa [withIO,hq] using hi
        · have hsrc : r 18=tagStream tail := by simpa [groups,hq] using hsource
          simpa [withIO,hq,hsrc] using hi
      · have hi := hp.1 20 (by decide) (by decide) (by decide)
        by_cases hq : AnchorInputMachine.StrictQuad x y z current
        · by_cases hd : quartetTag t x y z current=data [x,y,z,current] <;>
            simpa [withIO,hq,TreeWordScoreQuad.scoreAcc,emits,mismatchWord,tag,hd] using hi
        · simpa [withIO,hq,emits] using hi)
  have hr := streamLoop_runs TreeWordScoreQuad.program (18 : Fin 32) 20 slot (by decide) 17
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) bodyWrites (by decide) (by decide) (by decide) (by decide)
    n S (TreeWordScoreQuad.clock S) nS groups emits suffix reference hn small (by
      simpa [groups,AnchorInputMachine.groupValues,fourthValues] using source) hgroup
  simpa only [fourth,fourthClock,fourthWrites,slot,emits,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] using hr

def thirdClock (S : Nat) : Nat := S*(fourthClock S+15)+16

theorem third_runs (n S x y : Nat) (t : Tree Nat) (valid : onLabels n t)
    (nS : n≤ S) (size : (outputCode t).length≤ S) (hxn : x< n) (hyn : y< n)
    (data : Profile) (suffix : List (Fin 3)) (reference : Registers)
    (setup : Setup t reference) (small : StreamSmall S (18 : Fin 32) 20 reference)
    (hn : reference 19=unary n) (hx : reference 1=unary x) (hy : reference 2=unary y)
    (source : reference 18=tagStream (thirdValues n x y data++suffix)) :
    third.Runs (thirdClock S) reference
      (StreamPost n S (18 : Fin 32) 20 (fun cursor => fourthWords n x y cursor t data)
        suffix reference thirdWrites 3 23 27) := by
  let slot : Fin 3 → Fin 32 := ![19,23,27]
  let groups := fun cursor => fourthValues n x y cursor data
  let emits := fun cursor => fourthWords n x y cursor t data
  have hgroup : ∀ current : Nat,current< n → ∀ r : Registers,
      StreamFrame (streamMutable fourthWrites slot 3) r reference → StreamSmall S (18 : Fin 32) 20 r →
      r (slot 0)=unary n → r 3=unary current → ∀ tail : List (Fin 3),
      r 18=tagStream (groups current++tail) →
      fourth.Runs (fourthClock S) r
        (fun final => StreamFrame fourthWrites final r ∧ StreamSmall S (18 : Fin 32) 20 final ∧
          final 18=tagStream tail ∧ final 20=(emits current).reverse++r 20) := by
    intro current hc r hf hs hnCurrent hcurrent tail hsource
    have hpSetup : Setup t r := Setup.frame t reference r thirdWrites setup writes_safe.2.2.1 hf
    have hpX : r 1=unary x := (hf 1 (by decide)).trans hx
    have hpY : r 2=unary y := (hf 2 (by decide)).trans hy
    have hr := fourth_runs n S x y current t valid nS size hxn hyn hc data tail r hpSetup hs hnCurrent hpX hpY hcurrent hsource
    exact hr.post (fun final hp => ⟨hp.1,hp.2.1,hp.2.2.1,by
      simpa only [emits,fourthWords] using hp.2.2.2.1⟩)
  have hr := streamLoop_runs fourth (18 : Fin 32) 20 slot (by decide) 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) fourthWrites (by decide) (by decide) (by decide) (by decide)
    n S (fourthClock S) nS groups emits suffix reference hn small (by
      simpa [groups,AnchorInputMachine.groupValues,thirdValues] using source) hgroup
  simpa only [third,thirdClock,thirdWrites,slot,emits,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] using hr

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
    have hpSetup : Setup t r := Setup.frame t reference r secondWrites setup writes_safe.2.2.2.1 hf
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
    have hpSetup : Setup t r := Setup.frame t reference r allWrites setup writes_safe.2.2.2.2 hf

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

/-- The four concrete range loops compute the exact original quartet score
from the literal ordered profile stream, as unary true bits. -/
theorem score_runs (n S : Nat) (t : Tree Nat) (valid : onLabels n t)
    (nS : n≤ S) (size : (outputCode t).length≤ S) (data : Profile) (reference : Registers)
    (setup : Setup t reference) (small : StreamSmall S (18 : Fin 32) 20 reference)
    (hn : reference 19=unary n)
    (source : reference 18=tagStream ((choose 4 (List.range n)).map data)) :
    program.Runs (allClock S) reference
      (fun final => StreamFrame allWrites final reference ∧ StreamSmall S (18 : Fin 32) 20 final ∧
        Setup t final ∧ final 18=[] ∧ final 20=unary (score 4 n data t)++reference 20) := by
  have hsource : reference 18=tagStream (allValues n data++[]) := by
    simpa only [TreeWordScoreData.allValues_order,List.append_nil] using source
  have hr := all_runs n S t valid nS size data [] reference setup small hn hsource
  exact hr.post (by
    intro final hp
    refine ⟨hp.1,hp.2.1,Setup.frame t reference final allWrites setup writes_safe.2.2.2.2 hp.1,?_,?_⟩
    · simpa [tagStream] using hp.2.2.1
    · have hacc : final 20=(allWords n t data).reverse++reference 20 := hp.2.2.2.1
      simpa only [TreeWordScoreData.scoreWord_reverse] using hacc)

theorem allClock_polynomial (S : Nat) : allClock S≤ 11200*(S+1)^7 := by
  dsimp only [allClock,secondClock,thirdClock,fourthClock,TreeWordScoreQuad.clock]
  nlinarith [Nat.zero_le (S^2),Nat.zero_le (S^3),Nat.zero_le (S^4),Nat.zero_le (S^5),Nat.zero_le (S^6),Nat.zero_le (S^7)]

end QuartetApprox.TreeWordScoreLoops
