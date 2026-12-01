module
public import QuartetApprox.MinCutWordRemember
@[expose] public section
namespace QuartetApprox.MinCut.Word
open WordProgram

private theorem runs_choose_yes {Q R : Type} (A : WordProgram 16 Q)
    (B : WordProgram 16 R) (fuel : Nat) (r : RegisterFile 16)
    (post : RegisterFile 16 → Prop) (he : A.Runs fuel r post) :
    (chooseProgram A B true).Runs fuel r post := by
  obtain ⟨final,he,hpost⟩ := he
  have hm := chooseProgram_eval_left A B true fuel ⟨A.start,r⟩
  rw [he,Option.map_some] at hm
  exact ⟨final.mapState .inl,by simpa only [chooseProgram,ite_true,WordConfig.mapState] using hm,hpost⟩

private theorem runs_choose_no {Q R : Type} (A : WordProgram 16 Q)
    (B : WordProgram 16 R) (fuel : Nat) (r : RegisterFile 16)
    (post : RegisterFile 16 → Prop) (he : B.Runs fuel r post) :
    (chooseProgram A B false).Runs fuel r post := by
  obtain ⟨final,he,hpost⟩ := he
  have hm := chooseProgram_eval_right A B false fuel ⟨B.start,r⟩
  rw [he,Option.map_some] at hm
  exact ⟨final.mapState .inr,by simpa only [chooseProgram,Bool.false_eq_true,ite_false,WordConfig.mapState] using hm,hpost⟩

private theorem runs_halt (fuel : Nat) (positive : 1≤fuel) (r : RegisterFile 16) :
    (haltProgram 16).Runs fuel r (fun out => out=r) := by
  exact (show (haltProgram 16).Runs 1 r (fun out => out=r) from
    ⟨⟨(),r⟩,haltProgram_eval r,rfl⟩).mono positive

def tryPairProgram := branch pairFetchProgram
  (fun q => chooseProgram rememberProgram (haltProgram 16) (fetchFlag q))

def pairProgram := branch (WordTest.program (14 : Fin 17))
  (fun q => chooseProgram (haltProgram 16) tryPairProgram (q == .nonempty))

noncomputable def triedPair {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (W : Nat) (state : Flow.SearchState (Fin n))
    (x y : Fin n) (r : RegisterFile 16) : RegisterFile 16 :=
  if fetchFlag (candidateTerminal c f W state x y) then
    remembered (pairFetched c f W state x y r)
  else pairFetched c f W state x y r

noncomputable def pairResult {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (W : Nat) (state : Flow.SearchState (Fin n))
    (x y : Fin n) (r : RegisterFile 16) : RegisterFile 16 :=
  if r 14=[] then triedPair c f W state x y r else r

theorem runs_tryPair {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (W : Nat) (capacityBound : ∀ x y,c x y≤W)
    (skew : ∀ x y,f x y= -f y x) (bound : ∀ x y,f x y≤(c x y : Int))
    (state : Flow.SearchState (Fin n)) (x y : Fin n) (r : RegisterFile 16)
    (S : Nat) (size : ∀ i,(r i).length≤S) (big : 2*W≤S)
    (hcap : r 0=capacityArray c) (hflow : r 1=flowArray W f)
    (hstate : r 2=stateArray state) (hx : r 3=nodeWord x) (hy : r 4=nodeWord y)
    (hW : r 5=List.replicate W true) :
    tryPairProgram.Runs (300*(S+1)) r (fun out => out=triedPair c f W state x y r) := by
  let fetched := pairFetched c f W state x y r
  let terminal := candidateTerminal c f W state x y
  have he := eval_pairFetch c f W state x y r S size hcap hflow hstate hx hy hW
  have sz : ∀ i,(fetched i).length≤S :=
    pairFetched_size c f W capacityBound skew bound state x y r S size big hcap hflow hstate hW
  have continuation : (chooseProgram rememberProgram (haltProgram 16) (fetchFlag terminal)).Runs
      (24*(S+1)) fetched (fun out => out=triedPair c f W state x y r) := by
    cases flag : fetchFlag terminal
    · have hh := runs_halt (24*(S+1)) (by omega) fetched
      have flag' : fetchFlag (candidateTerminal c f W state x y)=false := flag
      have hh' : (haltProgram 16).Runs (24*(S+1)) fetched
          (fun out => out=triedPair c f W state x y r) :=
        hh.post (fun out hout => by simpa only [triedPair,flag',Bool.false_eq_true,ite_false,fetched] using hout)
      exact runs_choose_no _ _ _ _ _ hh'
    · have hm := eval_remember fetched S sz
      have flag' : fetchFlag (candidateTerminal c f W state x y)=true := flag
      have hm' : rememberProgram.Runs (24*(S+1)) fetched (fun out => out=triedPair c f W state x y r) :=
        ⟨_,hm,by simp only [triedPair,flag',ite_true,fetched]⟩
      exact runs_choose_yes _ _ _ _ _ hm'
  obtain ⟨final,hfinal,hpost⟩ := continuation
  have hall := branch_eval pairFetchProgram
    (fun q => chooseProgram rememberProgram (haltProgram 16) (fetchFlag q))
    (270*(S+1)) ⟨pairFetchProgram.start,r⟩ ⟨terminal,fetched⟩ (24*(S+1)) final he hfinal
  have hr : tryPairProgram.Runs (270*(S+1)+24*(S+1)+1) r
      (fun out => out=triedPair c f W state x y r) := ⟨_,hall,hpost⟩
  exact hr.mono (by omega)

/-- This body inspects the current pair only until the first eligible pair is
found. Later calls preserve the saved witness and all registers exactly. -/
theorem runs_pair {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (W : Nat) (capacityBound : ∀ x y,c x y≤W)
    (skew : ∀ x y,f x y= -f y x) (bound : ∀ x y,f x y≤(c x y : Int))
    (state : Flow.SearchState (Fin n)) (x y : Fin n) (r : RegisterFile 16)
    (S : Nat) (size : ∀ i,(r i).length≤S) (big : 2*W≤S)
    (hcap : r 0=capacityArray c) (hflow : r 1=flowArray W f)
    (hstate : r 2=stateArray state) (hx : r 3=nodeWord x) (hy : r 4=nodeWord y)
    (hW : r 5=List.replicate W true) :
    pairProgram.Runs (400*(S+1)) r (fun out => out=pairResult c f W state x y r) := by
  have ht := eval_wordStatus (14 : Fin 17) r
  have continuation : (chooseProgram (haltProgram 16) tryPairProgram
      (wordStatus (r 14) == .nonempty)).Runs (300*(S+1)) r
      (fun out => out=pairResult c f W state x y r) := by
    by_cases empty : r 14=[]
    · have htry := runs_tryPair c f W capacityBound skew bound state x y r S size big
        hcap hflow hstate hx hy hW
      have htry' : tryPairProgram.Runs (300*(S+1)) r
          (fun out => out=pairResult c f W state x y r) :=
        htry.post (fun out hout => by simpa only [pairResult,empty,ite_true] using hout)
      have hflag : (wordStatus (r 14) == WordTestState.nonempty)=false := by
        rw [wordStatus,if_pos empty]
        decide
      rw [hflag]
      exact runs_choose_no (haltProgram 16) tryPairProgram _ _ _ htry'
    · have hhalt := runs_halt (300*(S+1)) (by omega) r
      have hhalt' : (haltProgram 16).Runs (300*(S+1)) r
          (fun out => out=pairResult c f W state x y r) :=
        hhalt.post (fun out hout => by simpa only [pairResult,empty,ite_false] using hout)
      have hflag : (wordStatus (r 14) == WordTestState.nonempty)=true := by
        rw [wordStatus,if_neg empty]
        decide
      rw [hflag]
      exact runs_choose_yes (haltProgram 16) tryPairProgram _ _ _ hhalt'
  obtain ⟨final,hfinal,hpost⟩ := continuation
  have hall := branch_eval (WordTest.program (14 : Fin 17))
    (fun q => chooseProgram (haltProgram 16) tryPairProgram (q == .nonempty))
    3 ⟨.read,r⟩ ⟨wordStatus (r 14),r⟩ (300*(S+1)) final ht hfinal
  have hr : pairProgram.Runs (3+300*(S+1)+1) r
      (fun out => out=pairResult c f W state x y r) := ⟨_,hall,hpost⟩
  exact hr.mono (by omega)

theorem pairResult_sources {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (W : Nat) (state : Flow.SearchState (Fin n))
    (x y : Fin n) (r : RegisterFile 16) (j : Fin 6) :
    pairResult c f W state x y r (Fin.castLE (by decide : 6≤17) j)=
      r (Fin.castLE (by decide : 6≤17) j) := by
  unfold pairResult triedPair
  split_ifs
  · rw [remembered_frame _ _ (by have h := j.isLt; intro e; have he := congrArg (fun k : Fin 17 => k.val) e; simp at he; omega)
      (by have h := j.isLt; intro e; have he := congrArg (fun k : Fin 17 => k.val) e; simp at he; omega)
      (by have h := j.isLt; intro e; have he := congrArg (fun k : Fin 17 => k.val) e; simp at he; omega)
      (by have h := j.isLt; intro e; have he := congrArg (fun k : Fin 17 => k.val) e; simp at he; omega)]
    exact pairFetched_low c f W state x y r j
  · exact pairFetched_low c f W state x y r j
  · rfl

theorem pairResult_size {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (W : Nat) (capacityBound : ∀ x y,c x y≤W)
    (skew : ∀ x y,f x y= -f y x) (bound : ∀ x y,f x y≤(c x y : Int))
    (state : Flow.SearchState (Fin n)) (x y : Fin n) (r : RegisterFile 16)
    (S : Nat) (size : ∀ i,(r i).length≤S) (big : 2*W≤S) (positive : 1≤S)
    (hcap : r 0=capacityArray c) (hflow : r 1=flowArray W f)
    (hstate : r 2=stateArray state) (hW : r 5=List.replicate W true) :
    ∀ i,(pairResult c f W state x y r i).length≤S := by
  have sz := pairFetched_size c f W capacityBound skew bound state x y r S size big hcap hflow hstate hW
  unfold pairResult triedPair
  split_ifs with empty flag
  · exact remembered_size _ S sz positive ((pairFetched_high c f W state x y r 14 (by decide)).trans empty)
  · exact sz
  · exact size

end QuartetApprox.MinCut.Word
