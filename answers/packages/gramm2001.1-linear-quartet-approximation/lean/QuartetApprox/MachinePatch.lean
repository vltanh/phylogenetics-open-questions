module
public import QuartetApprox.BoundedWords
@[expose] public noncomputable section
namespace QuartetApprox

/-- The finite dispatcher retains every state of the original machine. -/
inductive PatchState (N L : Nat) (M : Machine) where
  | scan (acc : BoundedWord N)
  | lookup (q : WordState N L)
  | rewind (remaining : Fin (N+1))
  | original (q : Fin (M.states+1))
  deriving DecidableEq, Fintype

/-- Scan at most N bits. Short inputs use a finite table; longer ones are
rewound and passed unchanged to the original finite-control tape machine. -/
def patchControl (M : Machine) (N L : Nat) (f : BoundedWord N → BoundedWord L) :
    FiniteControl (PatchState N L M) where
  start := .scan ⟨[], by simp⟩
  transition q symbol := match q with
    | .scan acc => match symbol with
      | .blank => ((wordLookup N L f).transition (.read acc) symbol).map
          (fun (next,written,dir) => (.lookup next,written,dir))
      | .bit b =>
        if h : acc.val.length<N then
          some (.scan ⟨acc.val++[b], by simp; omega⟩,.bit b,true)
        else if hN : N=0 then (M.transition 0 symbol).map
          (fun (next,written,dir) => (.original next,written,dir))
        else some (.rewind ⟨N-1, by omega⟩,symbol,false)
    | .lookup q => ((wordLookup N L f).transition q symbol).map
        (fun (next,written,dir) => (.lookup next,written,dir))
    | .rewind remaining =>
        if h : remaining.val=0 then (M.transition 0 symbol).map
          (fun (next,written,dir) => (.original next,written,dir))
        else some (.rewind ⟨remaining.val-1, by omega⟩,symbol,false)
    | .original q => (M.transition q symbol).map
        (fun (next,written,dir) => (.original next,written,dir))

namespace patchControl

theorem lookup_run (M : Machine) (N L : Nat) (f : BoundedWord N → BoundedWord L)
    (fuel : Nat) (q : WordState N L) (left : List Symbol) (here : Symbol) (right : List Symbol) :
    (patchControl M N L f).run fuel ⟨.lookup q,left,here,right⟩ =
      (wordLookup N L f).run fuel ⟨q,left,here,right⟩ := by
  induction fuel generalizing q left here right with
  | zero => rfl
  | succ fuel ih =>
    simp only [FiniteControl.run,patchControl]
    cases h : (wordLookup N L f).transition q here with
    | none => rfl
    | some step =>
      rcases step with ⟨next,written,dir⟩
      cases dir with
      | false => simpa only [patchControl,Option.map_some] using ih next left.tail (left.headD .blank) (written::right)
      | true => simpa only [patchControl,Option.map_some] using ih next (written::left) (right.headD .blank) right.tail

theorem original_run (M : Machine) (N L : Nat) (f : BoundedWord N → BoundedWord L)
    (fuel : Nat) (q : Fin (M.states+1)) (left : List Symbol) (here : Symbol) (right : List Symbol) :
    (patchControl M N L f).run fuel ⟨.original q,left,here,right⟩ =
      run M fuel ⟨q,left,here,right⟩ := by
  induction fuel generalizing q left here right with
  | zero => rfl
  | succ fuel ih =>
    simp only [FiniteControl.run,patchControl,run]
    cases h : M.transition q here with
    | none => rfl
    | some step =>
      rcases step with ⟨next,written,dir⟩
      cases dir with
      | false => simpa only [patchControl,Option.map_some] using ih next left.tail (left.headD .blank) (written::right)
      | true => simpa only [patchControl,Option.map_some] using ih next (written::left) (right.headD .blank) right.tail

theorem rewind_zero (M : Machine) (N L : Nat) (f : BoundedWord N → BoundedWord L)
    (fuel : Nat) (left : List Symbol) (here : Symbol) (right : List Symbol) :
    (patchControl M N L f).run fuel ⟨.rewind 0,left,here,right⟩ =
      run M fuel ⟨0,left,here,right⟩ := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    have ht : (patchControl M N L f).transition (.rewind 0) here =
        (M.transition 0 here).map (fun (q,s,d) => (PatchState.original q,s,d)) := rfl
    rw [FiniteControl.run,ht,run]
    cases h : M.transition 0 here with
    | none => rfl
    | some step =>
      rcases step with ⟨next,written,dir⟩
      cases dir with
      | false => simpa only [Option.map_some] using original_run M N L f fuel next left.tail (left.headD .blank) (written::right)
      | true => simpa only [Option.map_some] using original_run M N L f fuel next (written::left) (right.headD .blank) right.tail

/-- A bounded counter restores the original input, without a tape marker. -/
theorem rewind (M : Machine) (N L : Nat) (f : BoundedWord N → BoundedWord L)
    (pre : List Bool) (bound : pre.length≤N) (fuel : Nat)
    (left : List Symbol) (here : Symbol) (right : List Symbol) :
    (patchControl M N L f).run (pre.length+fuel)
      ⟨.rewind ⟨pre.length,by omega⟩,pre.reverse.map Symbol.bit++left,here,right⟩ =
      run M fuel ⟨0,left,(pre.map Symbol.bit++here::right).headD .blank,
        (pre.map Symbol.bit++here::right).tail⟩ := by
  induction pre using List.reverseRecOn generalizing here right with
  | nil => simpa using rewind_zero M N L f fuel left here right
  | append_singleton pre b ih =>
    have hp : pre.length≤N := by simp at bound; omega
    have hn : pre.length+1≠0 := by omega
    simpa [List.length_append,List.length_singleton,Nat.add_assoc,Nat.add_left_comm,
      Nat.add_comm,List.reverse_append,List.map_append,List.append_assoc,
      FiniteControl.run,patchControl] using ih hp (.bit b) (here::right)

/-- Prefix scanning preserves the input tape exactly. -/
theorem scan (M : Machine) (N L : Nat) (f : BoundedWord N → BoundedWord L)
    (acc : BoundedWord N) (pre : List Bool) (bound : acc.val.length+pre.length≤N)
    (fuel : Nat) (left suffix : List Symbol) :
    (patchControl M N L f).run (pre.length+fuel)
      ⟨.scan acc,left,(pre.map Symbol.bit++suffix).headD .blank,
        (pre.map Symbol.bit++suffix).tail⟩ =
    (patchControl M N L f).run fuel
      ⟨.scan ⟨acc.val++pre,by simpa using bound⟩,
        pre.reverse.map Symbol.bit++left,suffix.headD .blank,suffix.tail⟩ := by
  induction pre generalizing acc left with
  | nil => simp
  | cons b bs ih =>
    have hlt : acc.val.length<N := by simp at bound; omega
    have hb : (acc.val++[b]).length+bs.length≤N := by simp; simp at bound; omega
    simpa [List.length_cons,Nat.succ_add,FiniteControl.run,patchControl,hlt,
      List.reverse_cons,List.map_append,List.append_assoc] using
      ih ⟨acc.val++[b],by simp; omega⟩ hb (Symbol.bit b::left)

theorem scan_blank (M : Machine) (N L : Nat) (f : BoundedWord N → BoundedWord L)
    (acc : BoundedWord N) (fuel : Nat) (left : List Symbol) :
    (patchControl M N L f).run fuel ⟨.scan acc,left,.blank,[]⟩ =
      (wordLookup N L f).run fuel ⟨.read acc,left,.blank,[]⟩ := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    let out := f acc
    let total : Fin (L+1) := ⟨out.val.length,by have ho := out.property; omega⟩
    have ht : (patchControl M N L f).transition (.scan acc) .blank =
        some (.lookup (.emit out total),.blank,true) := rfl
    have hw : (wordLookup N L f).transition (.read acc) .blank =
        some (.emit out total,.blank,true) := rfl
    rw [FiniteControl.run,ht,FiniteControl.run,hw]
    exact lookup_run M N L f fuel (.emit out total) (.blank::left) .blank []

/-- The bounded branch has precisely the same output and runtime as lookup. -/
theorem small (M : Machine) (N L : Nat) (f : BoundedWord N → BoundedWord L)
    (input : BoundedWord N) :
    (patchControl M N L f).run (input.val.length+2*(f input).val.length+2)
      ⟨(patchControl M N L f).start,[],(input.val.map Symbol.bit).headD .blank,
        (input.val.map Symbol.bit).tail⟩ = some (f input).val := by
  have hs := scan M N L f ⟨[],by simp⟩ input.val (by simpa using input.property)
    (2*(f input).val.length+2) [] []
  simp only [List.nil_append,List.append_nil] at hs
  have hw := wordLookup.scan N L f ⟨[],by simp⟩ input.val (by simpa using input.property)
    (2*(f input).val.length+2) []
  simp only [List.nil_append,List.append_nil] at hw
  change (patchControl M N L f).run (input.val.length+(2*(f input).val.length+2))
    ⟨.scan ⟨[],by simp⟩,[],(input.val.map Symbol.bit).headD .blank,(input.val.map Symbol.bit).tail⟩ = _
  rw [hs]
  simp only [List.headD_nil,List.tail_nil]
  rw [scan_blank,← hw]
  exact wordLookup.complete N L f input

/-- Once the prefix reaches the bound, a nonblank symbol selects the original
machine. Exactly N reverse moves restore the initial head location. -/
theorem overflow (M : Machine) (N L : Nat) (f : BoundedWord N → BoundedWord L)
    (pre : List Bool) (hlen : pre.length=N) (fuel : Nat) (b : Bool) (right : List Symbol) :
    (patchControl M N L f).run (N+fuel)
      ⟨.scan ⟨pre,by omega⟩,pre.reverse.map Symbol.bit,.bit b,right⟩ =
      run M fuel ⟨0,[],(pre.map Symbol.bit++Symbol.bit b::right).headD .blank,
        (pre.map Symbol.bit++Symbol.bit b::right).tail⟩ := by
  cases pre using List.reverseRecOn with
  | nil =>
    simp only [List.length_nil] at hlen
    subst N
    cases fuel with
    | zero => rfl
    | succ fuel =>
      simp only [Nat.zero_add,FiniteControl.run,patchControl,List.length_nil,
        Nat.lt_irrefl,ite_false,ite_true,run,List.map_nil,List.nil_append,List.headD_cons,List.tail_cons]
      cases h : M.transition 0 (.bit b) with
      | none => rfl
      | some step =>
        rcases step with ⟨next,written,dir⟩
        cases dir with
        | false => simpa [patchControl] using original_run M 0 L f fuel next [] .blank (written::right)
        | true => simpa [patchControl] using original_run M 0 L f fuel next [written] (right.headD .blank) right.tail
  | append_singleton pre a ih =>
    have hp : pre.length≤N := by simp at hlen; omega
    have hn : N≠0 := by simp at hlen; omega
    have hl : ¬ (pre++[a]).length<N := by omega
    have hl' : ¬ pre.length+1<N := by simp at hlen; omega
    have hr : N-1=pre.length := by simp at hlen; omega
    have ht : (patchControl M N L f).transition (.scan ⟨pre++[a],by omega⟩) (.bit b) =
        some (.rewind ⟨pre.length,by omega⟩,.bit b,false) := by
      simp [patchControl,hl,hl',hn,hr]
    rw [show N+fuel=(pre.length+fuel)+1 by simp at hlen; omega,
      FiniteControl.run,ht]
    simpa only [List.reverse_append,List.reverse_singleton,List.map_append,
      List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.headD_cons,
      List.tail_cons,List.append_assoc,List.append_nil] using
      rewind M N L f pre hp fuel [] (.bit a) (.bit b::right)

/-- Long inputs are simulated with a constant 2N extra tape steps. -/
theorem large (M : Machine) (N L : Nat) (f : BoundedWord N → BoundedWord L)
    (input : List Bool) (hinput : N < input.length) (fuel : Nat) :
    (patchControl M N L f).run (2*N+fuel)
      ⟨(patchControl M N L f).start,[],(input.map Symbol.bit).headD .blank,
        (input.map Symbol.bit).tail⟩ =
    run M fuel ⟨0,[],(input.map Symbol.bit).headD .blank,(input.map Symbol.bit).tail⟩ := by
  let pre := input.take N
  have hp : pre.length=N := by simp [pre,List.length_take,Nat.min_eq_left hinput.le]
  have he : input=pre++input.drop N := (List.take_append_drop N input).symm
  have hs := scan M N L f ⟨[],by simp⟩ pre (by simp [hp]) (N+fuel)
    [] ((input.drop N).map Symbol.bit)
  simp only [List.nil_append,List.append_nil] at hs
  rw [show 2*N+fuel=N+(N+fuel) by omega]
  change (patchControl M N L f).run (N+(N+fuel))
    ⟨.scan ⟨[],by simp⟩,[],(input.map Symbol.bit).headD .blank,(input.map Symbol.bit).tail⟩ = _
  conv_lhs => rw [he,List.map_append]
  simp only [hp] at hs
  rw [hs]
  have hdrop : input.drop N≠[] := by
    intro hh
    have hlen := congrArg List.length hh
    simp only [List.length_drop,List.length_nil] at hlen
    omega
  cases hd : input.drop N with
  | nil => exact False.elim (hdrop hd)
  | cons b bs =>
    simp only [List.map_cons,List.headD_cons,List.tail_cons]
    have h := overflow M N L f pre hp fuel b (bs.map Symbol.bit)
    simpa only [← List.map_cons,← List.map_append,← hd,← he] using h

/-- The lookup branch compiled into the exact original machine model. -/
theorem small_executes (M : Machine) (N L : Nat) (f : BoundedWord N → BoundedWord L)
    (input : BoundedWord N) :
    executes (patchControl M N L f).compile input.val (f input).val
      (input.val.length+2*(f input).val.length+2) :=
  FiniteControl.executes_of_run _ _ _ _ (small M N L f input)

/-- The original branch compiled into the exact original machine model. -/
theorem large_executes (M : Machine) (N L : Nat) (f : BoundedWord N → BoundedWord L)
    (input output : List Bool) (hinput : N < input.length) (fuel : Nat)
    (h : executes M input output fuel) :
    executes (patchControl M N L f).compile input output (2*N+fuel) := by
  apply FiniteControl.executes_of_run
  exact (large M N L f input hinput fuel).trans h

end patchControl
end QuartetApprox
