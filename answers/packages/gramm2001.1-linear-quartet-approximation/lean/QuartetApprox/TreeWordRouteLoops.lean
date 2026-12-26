module
public import QuartetApprox.TreeWordRouteStreamData
@[expose] public section
namespace QuartetApprox.TreeWordRouteLoops
open WordProgram
open TreeWordRelabel (unary)
open TreeWordScoreGuard (Registers Good)
open TreeWordTripleStreamData (thirdValues secondValues allValues)
open TreeWordRouteStreamData (emit thirdWords secondWords allWords)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def third := rangeProgram TreeWordRouteGuard.program (![19,23,27] : Fin 3 → Fin 32) 3
def second := rangeProgram third (![19,22,26] : Fin 3 → Fin 32) 2
def program := rangeProgram second (![19,21,25] : Fin 3 → Fin 32) 1
def bodyWrites := TreeWordRouteGuard.writes
def thirdWrites := streamMutable bodyWrites (![19,23,27] : Fin 3 → Fin 32) 3
def secondWrites := streamMutable thirdWrites (![19,22,26] : Fin 3 → Fin 32) 2
def allWrites := streamMutable secondWrites (![19,21,25] : Fin 3 → Fin 32) 1
def thirdClock (S : Nat) := S*(400*(S+1)+15)+16

theorem third_runs (n S x y : Nat) (classes : List (Fin 3)) (length : classes.length=n)
    (nS : n ≤ S) (hxn : x<n) (hyn : y<n) (data : Profile) (suffix : List (Fin 3)) (reference : Registers)
    (array : reference 15=encodeWords (TreeWordClassAt.words classes))
    (small : StreamSmall S (18 : Fin 32) 20 reference) (hn : reference 19=unary n)
    (hx : reference 1=unary x) (hy : reference 2=unary y)
    (source : reference 18=tagStream (thirdValues n x y data++suffix)) :
    third.Runs (thirdClock S) reference
      (StreamPost n S (18 : Fin 32) 20
        (fun z => if TreeWordTripleData.StrictTriple x y z then emit classes ![x,y,z] (data [x,y,z]) else [])
        suffix reference thirdWrites 3 23 27) := by
  let slot : Fin 3 → Fin 32 := ![19,23,27]
  let groups := fun z => if TreeWordTripleData.StrictTriple x y z then [data [x,y,z]] else []
  let emits := fun z => if TreeWordTripleData.StrictTriple x y z then emit classes ![x,y,z] (data [x,y,z]) else []
  have hgroup : ∀ current : Nat,current<n → ∀ r : Registers,
      StreamFrame (streamMutable bodyWrites slot 3) r reference → StreamSmall S (18 : Fin 32) 20 r →
      r (slot 0)=unary n → r 3=unary current → ∀ tail : List (Fin 3),
      r 18=tagStream (groups current++tail) →
      TreeWordRouteGuard.program.Runs (400*(S+1)) r
        (fun final => StreamFrame bodyWrites final r ∧ StreamSmall S (18 : Fin 32) 20 final ∧
          final 18=tagStream tail ∧ final 20=(emits current).reverse++r 20) := by
    intro current hc r hf hs hnCurrent hcurrent tail hsource
    let values : Fin 3 → Nat := ![x,y,current]
    have hb : ∀ i,values i<classes.length := by
      intro i
      rw [length]
      fin_cases i <;> simp [values] <;> omega
    have env : TreeWordRouteGuard.Environment classes values r := by
      refine ⟨hb,(hf 15 (by decide)).trans array,?_⟩
      intro i
      fin_cases i
      · simpa [values,TreeWordRouteBody.coordinateSlots] using (hf 1 (by decide)).trans hx
      · simpa [values,TreeWordRouteBody.coordinateSlots] using (hf 2 (by decide)).trans hy
      · simpa [values,TreeWordRouteBody.coordinateSlots] using hcurrent
    have hg : Good S r r := ⟨by intro j _ _ _; rfl,
      hs 29 (by decide) (by decide),hs 30 (by decide) (by decide),hs 31 (by decide) (by decide)⟩
    have hhead : TreeWordTripleData.StrictTriple (values 0) (values 1) (values 2) →
        r 18=tagBits (data [x,y,current])++tagStream tail := by
      intro hq
      have hq' : TreeWordTripleData.StrictTriple x y current := by simpa only [values,Matrix.cons_val] using hq
      simpa [groups,hq',tagStream] using hsource
    have hr := TreeWordRouteGuard.triple_runs classes values r r env S hs hg
      (data [x,y,current]) (tagStream tail) hhead
    exact hr.post (by
      intro final hp
      refine ⟨hp.1,hp.2.1,?_,?_⟩
      · have hi := hp.2.2.1
        by_cases hq : TreeWordTripleData.StrictTriple x y current
        · simpa [values,hq] using hi
        · have hsrc : r 18=tagStream tail := by simpa [groups,hq] using hsource
          simpa [values,hq,hsrc] using hi
      · have hi := hp.2.2.2
        by_cases hq : TreeWordTripleData.StrictTriple x y current <;>
          simpa [values,hq,emits,TreeWordRouteStreamData.emits_total] using hi)
  have hr := streamLoop_runs TreeWordRouteGuard.program (18 : Fin 32) 20 slot (by decide) 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) bodyWrites (by decide) (by decide) (by decide) (by decide)
    n S (400*(S+1)) nS groups emits suffix reference hn small (by
      simpa [groups,AnchorInputMachine.groupValues,thirdValues] using source) hgroup
  simpa only [third,thirdClock,thirdWrites,slot,emits,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] using hr

def secondClock (S : Nat) := S*(thirdClock S+15)+16

theorem second_runs (n S x : Nat) (classes : List (Fin 3)) (length : classes.length=n)
    (nS : n ≤ S) (hxn : x<n) (data : Profile) (suffix : List (Fin 3)) (reference : Registers)
    (array : reference 15=encodeWords (TreeWordClassAt.words classes))
    (small : StreamSmall S (18 : Fin 32) 20 reference) (hn : reference 19=unary n)
    (hx : reference 1=unary x) (source : reference 18=tagStream (secondValues n x data++suffix)) :
    second.Runs (secondClock S) reference
      (StreamPost n S (18 : Fin 32) 20 (fun y => thirdWords n x y classes data)
        suffix reference secondWrites 2 22 26) := by
  let slot : Fin 3 → Fin 32 := ![19,22,26]
  let groups := fun y => thirdValues n x y data
  let emits := fun y => thirdWords n x y classes data
  have hgroup : ∀ current : Nat,current<n → ∀ r : Registers,
      StreamFrame (streamMutable thirdWrites slot 2) r reference → StreamSmall S (18 : Fin 32) 20 r →
      r (slot 0)=unary n → r 2=unary current → ∀ tail : List (Fin 3),
      r 18=tagStream (groups current++tail) →
      third.Runs (thirdClock S) r
        (fun final => StreamFrame thirdWrites final r ∧ StreamSmall S (18 : Fin 32) 20 final ∧
          final 18=tagStream tail ∧ final 20=(emits current).reverse++r 20) := by
    intro current hc r hf hs hnCurrent hcurrent tail hsource
    have hr := third_runs n S x current classes length nS hxn hc data tail r
      ((hf 15 (by decide)).trans array) hs hnCurrent ((hf 1 (by decide)).trans hx) hcurrent hsource
    exact hr.post (fun final hp => ⟨hp.1,hp.2.1,hp.2.2.1,by
      simpa only [emits,thirdWords] using hp.2.2.2.1⟩)
  have hr := streamLoop_runs third (18 : Fin 32) 20 slot (by decide) 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) thirdWrites (by decide) (by decide) (by decide) (by decide)
    n S (thirdClock S) nS groups emits suffix reference hn small (by
      simpa [groups,AnchorInputMachine.groupValues,secondValues] using source) hgroup
  simpa only [second,secondClock,secondWrites,slot,emits,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] using hr

def allClock (S : Nat) := S*(secondClock S+15)+16

theorem all_runs (n S : Nat) (classes : List (Fin 3)) (length : classes.length=n)
    (nS : n ≤ S) (data : Profile) (suffix : List (Fin 3)) (reference : Registers)
    (array : reference 15=encodeWords (TreeWordClassAt.words classes))
    (small : StreamSmall S (18 : Fin 32) 20 reference) (hn : reference 19=unary n)
    (source : reference 18=tagStream (allValues n data++suffix)) :
    program.Runs (allClock S) reference
      (StreamPost n S (18 : Fin 32) 20 (fun x => secondWords n x classes data)
        suffix reference allWrites 1 21 25) := by
  let slot : Fin 3 → Fin 32 := ![19,21,25]
  let groups := fun x => secondValues n x data
  let emits := fun x => secondWords n x classes data
  have hgroup : ∀ current : Nat,current<n → ∀ r : Registers,
      StreamFrame (streamMutable secondWrites slot 1) r reference → StreamSmall S (18 : Fin 32) 20 r →
      r (slot 0)=unary n → r 1=unary current → ∀ tail : List (Fin 3),
      r 18=tagStream (groups current++tail) →
      second.Runs (secondClock S) r
        (fun final => StreamFrame secondWrites final r ∧ StreamSmall S (18 : Fin 32) 20 final ∧
          final 18=tagStream tail ∧ final 20=(emits current).reverse++r 20) := by
    intro current hc r hf hs hnCurrent hcurrent tail hsource
    have hr := second_runs n S current classes length nS hc data tail r
      ((hf 15 (by decide)).trans array) hs hnCurrent hcurrent hsource
    exact hr.post (fun final hp => ⟨hp.1,hp.2.1,hp.2.2.1,by
      simpa only [emits,secondWords] using hp.2.2.2.1⟩)
  have hr := streamLoop_runs second (18 : Fin 32) 20 slot (by decide) 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) secondWrites (by decide) (by decide) (by decide) (by decide)
    n S (secondClock S) nS groups emits suffix reference hn small (by
      simpa [groups,AnchorInputMachine.groupValues,allValues] using source) hgroup
  simpa only [program,allClock,allWrites,slot,emits,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] using hr

theorem requests_runs (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (e : Finset Nat) (he : e∈edgeNames B) (n S : Nat) (nS : n ≤ S) (data : Profile) (reference : Registers)
    (array : reference 15=encodeWords (TreeWordClassAt.words (TreeWordRouteData.classes B extra loc e n)))
    (small : StreamSmall S (18 : Fin 32) 20 reference) (hn : reference 19=unary n)
    (source : reference 18=tagStream ((choose 3 (List.range n)).map data)) :
    program.Runs (allClock S) reference
      (fun final => StreamFrame allWrites final reference ∧ StreamSmall S (18 : Fin 32) 20 final ∧
        final 18=[] ∧ final 20=
          (encodeWords ((TreeWordLocalInput.requests B extra loc (completeRequests n data) e).map
            TreeWordLocalInput.requestWord)).reverse++reference 20) := by
  have hsource : reference 18=tagStream (allValues n data++[]) := by
    simpa only [TreeWordTripleStreamData.allValues_order,List.append_nil] using source
  have hr := all_runs n S (TreeWordRouteData.classes B extra loc e n) (TreeWordRouteData.classes_length _ _ _ _ _)
    nS data [] reference array small hn hsource
  exact hr.post (by
    intro final hp
    refine ⟨hp.1,hp.2.1,?_,?_⟩
    · simpa [tagStream] using hp.2.2.1
    · have hacc : final 20=(allWords n (TreeWordRouteData.classes B extra loc e n) data).reverse++reference 20 := hp.2.2.2.1
      simpa only [TreeWordRouteStreamData.allWords_bytes B extra loc e he n data] using hacc)

theorem allClock_polynomial (S : Nat) : allClock S ≤ 1000*(S+1)^4 := by
  dsimp only [allClock,secondClock,thirdClock]
  nlinarith [Nat.zero_le (S^2),Nat.zero_le (S^3),Nat.zero_le (S^4),Nat.zero_le (S^5)]

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.TreeWordRouteLoops
