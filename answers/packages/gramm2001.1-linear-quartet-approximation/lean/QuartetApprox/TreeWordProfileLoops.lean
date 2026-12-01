module
public import QuartetApprox.TreeWordProfileGuard
public import QuartetApprox.TreeWordScoreLoops
@[expose] public section
namespace QuartetApprox.TreeWordProfileLoops
open WordProgram
open TreeWordRelabel (unary)
open TreeWordScoreGuard (Registers Good withIO)
open TreeWordScoreLoops (result_frame result_small)
open TreeWordTripleStreamData (thirdValues secondValues allValues)
open TreeWordProfileData (thirdWords secondWords allWords)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def third := rangeProgram TreeWordProfileGuard.program (![19,23,27] : Fin 3 → Fin 32) 3
def second := rangeProgram third (![19,22,26] : Fin 3 → Fin 32) 2
def program := rangeProgram second (![19,21,25] : Fin 3 → Fin 32) 1
def bodyWrites : Finset (Fin 32) := {18,20,29,30,31}
def thirdWrites := streamMutable bodyWrites (![19,23,27] : Fin 3 → Fin 32) 3
def secondWrites := streamMutable thirdWrites (![19,22,26] : Fin 3 → Fin 32) 2
def allWrites := streamMutable secondWrites (![19,21,25] : Fin 3 → Fin 32) 1
def thirdClock (S : Nat) := S*(200*(S+1)+15)+16

theorem third_runs (n S x y : Nat) (target : Fin 3 → Nat) (bound : ∀ i,target i<n)
    (nS : n ≤ S) (hxn : x<n) (hyn : y<n) (data : Profile) (suffix : List (Fin 3)) (reference : Registers)
    (saved : ∀ i,reference (TreeWordProfileMatch.targetSlots i)=unary (target i))
    (small : StreamSmall S (18 : Fin 32) 20 reference) (hn : reference 19=unary n)
    (hx : reference 1=unary x) (hy : reference 2=unary y)
    (source : reference 18=tagStream (thirdValues n x y data++suffix)) :
    third.Runs (thirdClock S) reference
      (StreamPost n S (18 : Fin 32) 20
        (fun z => if TreeWordTripleData.StrictTriple x y z then
          TreeWordProfileData.emission (target 0) (target 1) (target 2) x y z (data [x,y,z]) else [])
        suffix reference thirdWrites 3 23 27) := by
  let slot : Fin 3 → Fin 32 := ![19,23,27]
  let groups := fun z => if TreeWordTripleData.StrictTriple x y z then [data [x,y,z]] else []
  let emits := fun z => if TreeWordTripleData.StrictTriple x y z then
    TreeWordProfileData.emission (target 0) (target 1) (target 2) x y z (data [x,y,z]) else []
  have hgroup : ∀ current : Nat,current<n → ∀ r : Registers,
      StreamFrame (streamMutable bodyWrites slot 3) r reference → StreamSmall S (18 : Fin 32) 20 r →
      r (slot 0)=unary n → r 3=unary current → ∀ tail : List (Fin 3),
      r 18=tagStream (groups current++tail) →
      TreeWordProfileGuard.program.Runs (200*(S+1)) r
        (fun final => StreamFrame bodyWrites final r ∧ StreamSmall S (18 : Fin 32) 20 final ∧
          final 18=tagStream tail ∧ final 20=(emits current).reverse++r 20) := by
    intro current hc r hf hs hnCurrent hcurrent tail hsource
    let values : Fin 3 → Nat := ![x,y,current]
    have env : TreeWordProfileMatch.Environment S values target r := by
      refine ⟨?_,?_,?_,?_⟩
      · intro i
        fin_cases i
        · simpa [values,TreeWordProfileMatch.currentSlots] using (hf 1 (by decide)).trans hx
        · simpa [values,TreeWordProfileMatch.currentSlots] using (hf 2 (by decide)).trans hy
        · simpa [values,TreeWordProfileMatch.currentSlots] using hcurrent
      · intro i
        have hi : TreeWordProfileMatch.targetSlots i∉streamMutable bodyWrites slot 3 := by fin_cases i <;> decide
        exact (hf _ hi).trans (saved i)
      · intro i
        fin_cases i <;> simp [values] <;> omega
      · intro i
        exact (Nat.le_of_lt (bound i)).trans nS
    have hg : Good S r r := ⟨by intro j _ _ _; rfl,
      hs 29 (by decide) (by decide),hs 30 (by decide) (by decide),hs 31 (by decide) (by decide)⟩
    have hhead : TreeWordTripleData.StrictTriple (values 0) (values 1) (values 2) →
        r 18=tagBits (data [x,y,current])++tagStream tail := by
      intro hq
      have hq' : TreeWordTripleData.StrictTriple x y current := by simpa only [values,Matrix.cons_val] using hq
      simpa [groups,hq',tagStream] using hsource
    have hr := TreeWordProfileGuard.triple_runs S values target r r env hg (data [x,y,current]) (tagStream tail) hhead
    exact hr.post (by
      intro final hp
      refine ⟨result_frame S r final _ _ hp,result_small S r final _ _ hs hp,?_,?_⟩
      · have hi := hp.1 18 (by decide) (by decide) (by decide)
        by_cases hq : TreeWordTripleData.StrictTriple x y current
        · simpa [withIO,values,hq] using hi
        · have hsrc : r 18=tagStream tail := by simpa [groups,hq] using hsource
          simpa [withIO,values,hq,hsrc] using hi
      · have hi := hp.1 20 (by decide) (by decide) (by decide)
        by_cases hq : TreeWordTripleData.StrictTriple x y current <;>
          simpa [withIO,values,hq,emits,TreeWordProfileGuard.wantedAcc] using hi)
  have hr := streamLoop_runs TreeWordProfileGuard.program (18 : Fin 32) 20 slot (by decide) 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) bodyWrites (by decide) (by decide) (by decide) (by decide)
    n S (200*(S+1)) nS groups emits suffix reference hn small (by
      simpa [groups,AnchorInputMachine.groupValues,thirdValues] using source) hgroup
  simpa only [third,thirdClock,thirdWrites,slot,emits,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] using hr

def secondClock (S : Nat) := S*(thirdClock S+15)+16

theorem second_runs (n S x : Nat) (target : Fin 3 → Nat) (bound : ∀ i,target i<n)
    (nS : n ≤ S) (hxn : x<n) (data : Profile) (suffix : List (Fin 3)) (reference : Registers)
    (saved : ∀ i,reference (TreeWordProfileMatch.targetSlots i)=unary (target i))
    (small : StreamSmall S (18 : Fin 32) 20 reference) (hn : reference 19=unary n)
    (hx : reference 1=unary x) (source : reference 18=tagStream (secondValues n x data++suffix)) :
    second.Runs (secondClock S) reference
      (StreamPost n S (18 : Fin 32) 20 (fun y => thirdWords n (target 0) (target 1) (target 2) x y data)
        suffix reference secondWrites 2 22 26) := by
  let slot : Fin 3 → Fin 32 := ![19,22,26]
  let groups := fun y => thirdValues n x y data
  let emits := fun y => thirdWords n (target 0) (target 1) (target 2) x y data
  have hgroup : ∀ current : Nat,current<n → ∀ r : Registers,
      StreamFrame (streamMutable thirdWrites slot 2) r reference → StreamSmall S (18 : Fin 32) 20 r →
      r (slot 0)=unary n → r 2=unary current → ∀ tail : List (Fin 3),
      r 18=tagStream (groups current++tail) →
      third.Runs (thirdClock S) r
        (fun final => StreamFrame thirdWrites final r ∧ StreamSmall S (18 : Fin 32) 20 final ∧
          final 18=tagStream tail ∧ final 20=(emits current).reverse++r 20) := by
    intro current hc r hf hs hnCurrent hcurrent tail hsource
    have saved' (i : Fin 3) : r (TreeWordProfileMatch.targetSlots i)=unary (target i) :=
      (hf _ (by fin_cases i <;> decide)).trans (saved i)
    have hr := third_runs n S x current target bound nS hxn hc data tail r saved' hs hnCurrent
      ((hf 1 (by decide)).trans hx) hcurrent hsource
    exact hr.post (fun final hp => ⟨hp.1,hp.2.1,hp.2.2.1,by simpa only [emits,thirdWords] using hp.2.2.2.1⟩)
  have hr := streamLoop_runs third (18 : Fin 32) 20 slot (by decide) 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) thirdWrites (by decide) (by decide) (by decide) (by decide)
    n S (thirdClock S) nS groups emits suffix reference hn small (by
      simpa [groups,AnchorInputMachine.groupValues,secondValues] using source) hgroup
  simpa only [second,secondClock,secondWrites,slot,emits,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] using hr

def allClock (S : Nat) := S*(secondClock S+15)+16

theorem all_runs (n S : Nat) (target : Fin 3 → Nat) (bound : ∀ i,target i<n)
    (nS : n ≤ S) (data : Profile) (suffix : List (Fin 3)) (reference : Registers)
    (saved : ∀ i,reference (TreeWordProfileMatch.targetSlots i)=unary (target i))
    (small : StreamSmall S (18 : Fin 32) 20 reference) (hn : reference 19=unary n)
    (source : reference 18=tagStream (allValues n data++suffix)) :
    program.Runs (allClock S) reference
      (StreamPost n S (18 : Fin 32) 20 (fun x => secondWords n (target 0) (target 1) (target 2) x data)
        suffix reference allWrites 1 21 25) := by
  let slot : Fin 3 → Fin 32 := ![19,21,25]
  let groups := fun x => secondValues n x data
  let emits := fun x => secondWords n (target 0) (target 1) (target 2) x data
  have hgroup : ∀ current : Nat,current<n → ∀ r : Registers,
      StreamFrame (streamMutable secondWrites slot 1) r reference → StreamSmall S (18 : Fin 32) 20 r →
      r (slot 0)=unary n → r 1=unary current → ∀ tail : List (Fin 3),
      r 18=tagStream (groups current++tail) →
      second.Runs (secondClock S) r
        (fun final => StreamFrame secondWrites final r ∧ StreamSmall S (18 : Fin 32) 20 final ∧
          final 18=tagStream tail ∧ final 20=(emits current).reverse++r 20) := by
    intro current hc r hf hs hnCurrent hcurrent tail hsource
    have saved' (i : Fin 3) : r (TreeWordProfileMatch.targetSlots i)=unary (target i) :=
      (hf _ (by fin_cases i <;> decide)).trans (saved i)
    have hr := second_runs n S current target bound nS hc data tail r saved' hs hnCurrent hcurrent hsource
    exact hr.post (fun final hp => ⟨hp.1,hp.2.1,hp.2.2.1,by simpa only [emits,secondWords] using hp.2.2.2.1⟩)
  have hr := streamLoop_runs second (18 : Fin 32) 20 slot (by decide) 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) secondWrites (by decide) (by decide) (by decide) (by decide)
    n S (secondClock S) nS groups emits suffix reference hn small (by
      simpa [groups,AnchorInputMachine.groupValues,allValues] using source) hgroup
  simpa only [program,allClock,allWrites,slot,emits,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] using hr

theorem lookup_runs (n S a b c : Nat) (ha : a<n) (hb : b<n) (hc : c<n)
    (strict : TreeWordTripleData.StrictTriple a b c) (nS : n ≤ S) (data : Profile) (r : Registers)
    (saved : ∀ i,r (TreeWordProfileMatch.targetSlots i)=unary (![a,b,c] i))
    (small : StreamSmall S (18 : Fin 32) 20 r) (hn : r 19=unary n)
    (source : r 18=tagStream ((choose 3 (List.range n)).map data)) :
    program.Runs (allClock S) r (fun final => StreamFrame allWrites final r ∧
      StreamSmall S (18 : Fin 32) 20 final ∧ final 18=[] ∧
      final 20=(tagBits (data [a,b,c])).reverse++r 20) := by
  have bound (i : Fin 3) : (![a,b,c] i)<n := by fin_cases i <;> simp <;> assumption
  have hsource : r 18=tagStream (allValues n data++[]) := by
    simpa only [TreeWordTripleStreamData.allValues_order,List.append_nil] using source
  have hr := all_runs n S ![a,b,c] bound nS data [] r saved small hn hsource
  exact hr.post (by
    intro final hp
    refine ⟨hp.1,hp.2.1,?_,?_⟩
    · simpa [tagStream] using hp.2.2.1
    · have hacc : final 20=(allWords n a b c data).reverse++r 20 := hp.2.2.2.1
      simpa only [TreeWordProfileData.allWords_lookup n a b c data ha hb hc strict] using hacc)

theorem allClock_polynomial (S : Nat) : allClock S ≤ 500*(S+1)^4 := by
  dsimp only [allClock,secondClock,thirdClock]
  nlinarith [Nat.zero_le (S^2),Nat.zero_le (S^3),Nat.zero_le (S^4),Nat.zero_le (S^5)]

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.TreeWordProfileLoops
