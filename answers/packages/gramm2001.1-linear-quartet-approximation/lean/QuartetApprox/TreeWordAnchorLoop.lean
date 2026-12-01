module
public import QuartetApprox.TreeWordAnchorEvaluate
@[expose] public section
namespace QuartetApprox.TreeWordAnchor
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

def candidateCost (n : Nat) (data : Profile) (R : Nat → Tree Nat) (a : Nat) : Nat :=
  score 4 n data (anchorCandidate a (R a))

def nextBest (cost : Nat → Nat) (a b : Nat) : Nat := if cost a< cost b then a else b

def Code (n : Nat) (data : Profile) (R : Nat → Tree Nat) (best : Nat) (r : Registers) : Prop :=
  best< n ∧ r 34=inputCode 4 n data ∧ r 35=unary n ∧ Ready n r ∧
    r 32=outputCode (anchorCandidate best (R best)) ∧ r 33=unary (candidateCost n data R best)

def bodyWrites : Finset (Fin 66) := Finset.univ\bodyProtected
def loop (M : Machine) := rangeProgram (body M) loopSlots 36
def loopClock (C d S : Nat) : Nat := S*(bodyClock C d S+15)+16

theorem bookkeeping_safe : ∀ i : Fin 66,i=36 ∨ i=64 ∨ i=65 →
    i∉readyReads ∧ i≠32 ∧ i≠33 ∧ i≠34 ∧ i≠35 := by decide

theorem Code.update (n : Nat) (data : Profile) (R : Nat → Tree Nat) (best : Nat) (r : Registers)
    (i : Fin 66) (word : List Bool) (hi : i=36 ∨ i=64 ∨ i=65) (h : Code n data R best r) :
    Code n data R best (Function.update r i word) := by
  have safe := bookkeeping_safe i hi
  rcases h with ⟨hbest,hinput,hn,hready,hcode,hscore⟩
  refine ⟨hbest,?_,?_,?_,?_,?_⟩
  · simpa only [Function.update_of_ne (Ne.symm safe.2.2.2.1)] using hinput
  · simpa only [Function.update_of_ne (Ne.symm safe.2.2.2.2)] using hn
  · apply Ready.frame n r _ hready
    intro j hj
    have hji : j≠i := by intro he; subst j; exact safe.1 hj
    exact Function.update_of_ne hji word r
  · simpa only [Function.update_of_ne (Ne.symm safe.2.1)] using hcode
  · simpa only [Function.update_of_ne (Ne.symm safe.2.2.1)] using hscore

theorem body_frame (reference final : Registers) (h : ∀ j∈bodyProtected,final j=reference j) :
    StreamFrame bodyWrites final reference := by
  intro j hj
  have hp : j∈bodyProtected := by
    simpa only [bodyWrites,Finset.mem_sdiff,Finset.mem_univ,true_and,not_not] using hj
  exact h j hp

theorem loop_runs (M : Machine) (n C d S : Nat) (data : Profile) (R : Nat → Tree Nat)
    (inputSize : (inputCode 4 n data).length≤ S)
    (valid : ∀ a,a< n → onLabels (n-1) (R a))
    (exec : ∀ a,a< n → executes M (inputCode 3 (n-1) (normalizedAnchorData a data)) (outputCode (R a))
      (C*((inputCode 3 (n-1) (normalizedAnchorData a data)).length+1)^d))
    (codeSize : ∀ a,a< n → (outputCode (anchorCandidate a (R a))).length≤ S)
    (reference : Registers) (bound : WordBound S reference) (hcode : Code n data R 0 reference) :
    (loop M).Runs (loopClock C d S) reference (fun final => WordBound S final ∧
      Code n data R ((List.range n).foldl (fun best a => nextBest (candidateCost n data R) a best) 0) final) := by
  let cost := candidateCost n data R
  have hnS : n≤ S := (inputCode_n_le n data).trans inputSize
  have hbody : ∀ current : Nat,current< n → ∀ best r,
      StreamFrame (streamMutable bodyWrites loopSlots 36) r reference → WordBound S r → Code n data R best r →
      r (loopSlots 0)=unary n → r 36=unary current → r (loopSlots 2)=[] →
      (body M).Runs (bodyClock C d S) r (fun final => StreamFrame bodyWrites final r ∧
        WordBound S final ∧ Code n data R (nextBest cost current best) final) := by
    intro current hc best r hf hb hstate hn ha ht
    rcases hstate with ⟨hbest,hinput,hnCode,hready,hbestCode,hbestScore⟩
    have hr := body_runs M n current C d S data hc inputSize (R current) (valid current hc)
      (exec current hc) (codeSize current hc) r hinput ha hready hb (cost best) hbestScore
    exact hr.post (by
      intro final hp
      rcases hp with ⟨hselect,hmin,hreadyFinal,hboundFinal,hprotected⟩
      change final 32=(if cost current< cost best then outputCode (anchorCandidate current (R current)) else r 32) at hselect
      change final 33=unary (min (cost current) (cost best)) at hmin
      refine ⟨body_frame r final hprotected,hboundFinal,?_,?_,?_,hreadyFinal,?_,?_⟩
      · by_cases better : cost current< cost best <;> simp only [nextBest,better,ite_true,ite_false]
        · exact hc
        · exact hbest
      · exact (hprotected 34 (by decide)).trans hinput
      · exact (hprotected 35 (by decide)).trans hnCode
      · by_cases better : cost current< cost best
        · simpa only [nextBest,better,ite_true] using hselect
        · simpa only [nextBest,better,ite_false,hbestCode] using hselect
      · by_cases better : cost current< cost best
        · simpa only [nextBest,better,ite_true,min_eq_left (Nat.le_of_lt better)] using hmin
        · simpa only [nextBest,better,ite_false,min_eq_right (Nat.le_of_not_gt better)] using hmin)
  have hr := rangeFold_runs (body M) loopSlots copySlots_injective.2.2.2.2.2 36
    (by decide) (by decide) (by decide) bodyWrites (by decide) (by decide) (by decide) (by decide)
    n S (bodyClock C d S) hnS (nextBest cost) 0 (Code n data R)
    (by
      intro best r i word hi hh
      apply Code.update n data R best r i word _ hh
      simpa only [loopSlots,Matrix.cons_val,Matrix.cons_val_one] using hi)
    reference hcode.2.2.1 bound hcode hbody
  exact hr.post (fun final hp => ⟨hp.2.1,hp.2.2.1⟩)

theorem fold_best_spec (cost : Nat → Nat) (xs : List Nat) (initial : Nat) :
    let best := xs.foldl (fun best a => nextBest cost a best) initial
    best∈initial::xs ∧ ∀ a∈initial::xs,cost best≤ cost a := by
  induction xs generalizing initial with
  | nil => simp
  | cons x xs ih =>
    let selected := nextBest cost x initial
    have hp := ih selected
    have hselected : selected=initial ∨ selected=x := by
      by_cases h : cost x< cost initial <;> simp [selected,nextBest,h]
    have hleInitial : cost selected≤ cost initial := by
      by_cases h : cost x< cost initial <;> simp [selected,nextBest,h] <;> omega
    have hleX : cost selected≤ cost x := by
      by_cases h : cost x< cost initial <;> simp [selected,nextBest,h] <;> omega
    dsimp only at hp
    change _∈initial::x::xs ∧ _
    constructor
    · rcases List.mem_cons.mp hp.1 with he | hm
      · rcases hselected with hs | hs
        · exact List.mem_cons.mpr (Or.inl (he.trans hs))
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl (he.trans hs)))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
    · intro a ha
      have hbestSelected := hp.2 selected (by simp)
      rcases List.mem_cons.mp ha with he | hm
      · subst a
        exact hbestSelected.trans hleInitial
      · rcases List.mem_cons.mp hm with he | hm
        · subst a
          exact hbestSelected.trans hleX
        · exact hp.2 a (List.mem_cons_of_mem _ hm)

theorem fold_best_minimum (n : Nat) (positive : 0< n) (cost : Nat → Nat) :
    let best := (List.range n).foldl (fun best a => nextBest cost a best) 0
    best< n ∧ ∀ a,a< n → cost best≤ cost a := by
  have hp := fold_best_spec cost (List.range n) 0
  dsimp only at hp ⊢
  constructor
  · rcases List.mem_cons.mp hp.1 with he | hm
    · omega
    · exact List.mem_range.mp hm
  · intro a ha
    exact hp.2 a (List.mem_cons_of_mem _ (List.mem_range.mpr ha))

end QuartetApprox.TreeWordAnchor
