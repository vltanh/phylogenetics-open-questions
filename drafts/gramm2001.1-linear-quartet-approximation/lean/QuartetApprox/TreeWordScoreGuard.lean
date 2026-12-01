module
public import QuartetApprox.TreeWordScoreBody
public import QuartetApprox.MachineWordRuns
public import QuartetApprox.MachineAnchorDecoder
@[expose] public section
namespace QuartetApprox.TreeWordScoreGuard
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000
abbrev Registers := RegisterFile 31

def comparisonSlots (a b : Fin 32) : Fin 5 → Fin 32 := ![a,b,29,30,31]
theorem comparisonSlots_indices : Function.Injective (comparisonSlots 1 2) ∧
    Function.Injective (comparisonSlots 2 3) ∧ Function.Injective (comparisonSlots 3 17) := by decide

def CoreEq (r reference : Registers) : Prop :=
  ∀ i : Fin 32,i≠29 → i≠30 → i≠31 → r i=reference i

def WorkBound (n : Nat) (r : Registers) : Prop :=
  (r 29).length≤n ∧ (r 30).length≤n ∧ (r 31).length≤n

def Good (n : Nat) (reference r : Registers) : Prop := CoreEq r reference ∧ WorkBound n r

def withIO (r : Registers) (source acc : List Bool) : Registers :=
  Function.update (Function.update r 18 source) 20 acc

def Result (n : Nat) (reference : Registers) (source acc : List Bool) (r : Registers) : Prop :=
  Good n (withIO reference source acc) r

theorem comparison_good (n a b : Nat) (i j : Fin 32) (reference r : Registers)
    (h : Good n reference r) (ha : a≤n) (hb : b≤n) :
    Good n reference (UnaryCompare.compareRegisters (comparisonSlots i j) a b r) := by
  constructor
  · intro k h29 h30 h31
    rw [UnaryCompare.compareRegisters_frame (comparisonSlots i j) a b r k
      (by simpa [comparisonSlots] using h29) (by simpa [comparisonSlots] using h30)
      (by simpa [comparisonSlots] using h31)]
    exact h.1 k h29 h30 h31
  · constructor
    · simp [UnaryCompare.compareRegisters,comparisonSlots]
      omega
    · constructor
      · simp [UnaryCompare.compareRegisters,comparisonSlots]
        omega
      · simp [UnaryCompare.compareRegisters,comparisonSlots]

theorem withIO_good (n : Nat) (reference r : Registers) (source acc : List Bool)
    (h : Good n reference r) : Good n (withIO reference source acc) (withIO r source acc) := by
  constructor
  · intro i h29 h30 h31
    by_cases hi18 : i=18
    · subst i
      simp [withIO]
    · by_cases hi20 : i=20
      · subst i
        simp [withIO]
      · simpa only [withIO,Function.update_of_ne hi18,Function.update_of_ne hi20]
          using h.1 i h29 h30 h31
  · simpa only [WorkBound,withIO,Function.update_of_ne (show (29 : Fin 32)≠20 by decide),
      Function.update_of_ne (show (29 : Fin 32)≠18 by decide),
      Function.update_of_ne (show (30 : Fin 32)≠20 by decide),
      Function.update_of_ne (show (30 : Fin 32)≠18 by decide),
      Function.update_of_ne (show (31 : Fin 32)≠20 by decide),
      Function.update_of_ne (show (31 : Fin 32)≠18 by decide)] using h.2

theorem halt_runs (S : Nat) (reference r : Registers) (h : Good S reference r)
    (budget : Nat) (hb : 1≤ budget) :
    (haltProgram 31).Runs budget r (Result S reference (reference 18) (reference 20)) := by
  have heq : withIO reference (reference 18) (reference 20)=reference := by simp [withIO]
  have hh : (haltProgram 31).Runs 1 r (Result S reference (reference 18) (reference 20)) := by
    refine ⟨⟨(),r⟩,rfl,?_⟩
    simpa only [Result,heq] using h
  exact hh.mono hb

theorem score_runs (n S x y z w : Nat) (t : Tree Nat) (valid : onLabels n t)
    (hsize : (outputCode t).length≤ S) (hnS : n≤ S)
    (hxn : x< n) (hyn : y< n) (hzn : z< n) (hwn : w< n)
    (strict : AnchorInputMachine.StrictQuad x y z w)
    (reference r : Registers) (h : Good S reference r)
    (ht : reference 15=outputCode t)
    (hx : reference 1=unary x) (hy : reference 2=unary y)
    (hz : reference 3=unary z) (hw : reference 17=unary w)
    (clean : ∀ j : Fin 32,4≤ j.val → j.val≤ 11 → reference j=[])
    (scratch : ∀ j : Fin 32,j=0 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=16 → reference j=[])
    (value : Fin 3) (tail : List Bool) (source : reference 18=tagBits value++tail) :
    TreeWordScoreBody.program.Runs (TreeWordScoreBody.clock S) r
      (Result S reference tail (if quartetTag t x y z w != value then true::reference 20 else reference 20)) := by
  let values : Fin 4 → Nat := ![x,y,z,w]
  have hvalues : Function.Injective values := by
    intro i j he
    have hxy := strict.1
    have hyz := strict.2.1
    have hzw := strict.2.2
    fin_cases i <;> fin_cases j <;> simp_all [values] <;> omega
  have cover : ∀ j,values j∈labels t := by
    intro j
    apply valid.mem_iff.mpr
    fin_cases j <;> simp_all [values]
  have hframe (j : Fin 32) (hj : j.val<29) : r j=reference j :=
    h.1 j (by intro he; subst j; simp at hj) (by intro he; subst j; simp at hj)
      (by intro he; subst j; simp at hj)
  have he := TreeWordScoreBody.eval_score t (nodup_onLabels n t valid) S values hvalues cover value tail r
    ((hframe 15 (by decide)).trans ht) hsize (by intro j; fin_cases j <;> simp [values] <;> omega) (by
      intro j
      fin_cases j
      · simpa [TreeWordScoreBody.slots,TreeWordQuartet.labelSlots,values] using (hframe 1 (by decide)).trans hx
      · simpa [TreeWordScoreBody.slots,TreeWordQuartet.labelSlots,values] using (hframe 2 (by decide)).trans hy
      · simpa [TreeWordScoreBody.slots,TreeWordQuartet.labelSlots,values] using (hframe 3 (by decide)).trans hz
      · simpa [TreeWordScoreBody.slots,TreeWordQuartet.labelSlots,values] using (hframe 17 (by decide)).trans hw) (by
      intro j hj4 hj11
      exact (hframe _ (by dsimp [TreeWordScoreBody.slots]; omega)).trans (clean _ hj4 hj11)) (by
      intro j hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;>
        exact (hframe _ (by decide)).trans (scratch _ (by simp [TreeWordScoreBody.slots])))
    ((hframe 18 (by decide)).trans source)
  have hcounter := hframe 20 (by decide)
  have hfinal : TreeWordScoreBody.resultRegisters (quartetTag t x y z w != value) tail r=
      withIO r tail (if quartetTag t x y z w != value then true::reference 20 else reference 20) := by
    cases hdiff : (quartetTag t x y z w != value) <;>
      simp [TreeWordScoreBody.resultRegisters,withIO,hcounter,Function.update]
  change TreeWordScoreBody.program.eval (TreeWordScoreBody.clock S) ⟨.first,r⟩=
    some ⟨.done,TreeWordScoreBody.resultRegisters (quartetTag t x y z w != value) tail r⟩ at he
  rw [hfinal] at he
  exact ⟨_,he,withIO_good S reference r _ _ h⟩


theorem guard_runs {Q R : Type} (n a b : Nat) (i j : Fin 32)
    (hi : Function.Injective (comparisonSlots i j)) (reference r : Registers) (h : Good n reference r)
    (ha : r i=List.replicate a true) (hb : r j=List.replicate b true) (han : a≤n) (hbn : b≤n)
    (outcome : Ordering) (yes : WordProgram 31 Q) (no : WordProgram 31 R)
    (budget : Nat) (post : Registers → Prop)
    (hyes : compareTerminal (comparisonSlots i j) (.second (.second (UnaryCompare.result a b)))=some outcome →
      ∀ r,Good n reference r → yes.Runs budget r post)
    (hno : compareTerminal (comparisonSlots i j) (.second (.second (UnaryCompare.result a b)))≠some outcome →
      ∀ r,Good n reference r → no.Runs budget r post) :
    (compareGuard (comparisonSlots i j) outcome yes no).Runs (26*(n+1)+budget) r post := by
  let next := UnaryCompare.compareRegisters (comparisonSlots i j) a b r
  have hn := comparison_good n a b i j reference r h han hbn
  have hclock : (r (comparisonSlots i j 2)).length+(r (comparisonSlots i j 3)).length+
      (r (comparisonSlots i j 4)).length+7*a+7*b+2*min a b+25 ≤ 25*(n+1) := by
    apply compareClock_local _ a b n r
    · simpa [comparisonSlots] using h.2.1
    · simpa [comparisonSlots] using h.2.2.1
    · simpa [comparisonSlots] using h.2.2.2
    · exact han
    · exact hbn
  by_cases hf : compareTerminal (comparisonSlots i j) (.second (.second (UnaryCompare.result a b)))=some outcome
  · have hr := runs_compareGuard_yes (comparisonSlots i j) hi outcome yes no a b r budget post
      (by simpa [comparisonSlots] using ha) (by simpa [comparisonSlots] using hb) hf (hyes hf next hn)
    exact hr.mono (by omega)
  · have hr := runs_compareGuard_no (comparisonSlots i j) hi outcome yes no a b r budget post
      (by simpa [comparisonSlots] using ha) (by simpa [comparisonSlots] using hb) hf (hno hf next hn)
    exact hr.mono (by omega)


end QuartetApprox.TreeWordScoreGuard
