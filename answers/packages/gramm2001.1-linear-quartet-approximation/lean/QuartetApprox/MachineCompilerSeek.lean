module
public import QuartetApprox.MachineCompilerShift
public import QuartetApprox.MachineCompilerPop
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat} {Q : Type}

def seekPushContinuation (P : WordProgram K Q) (index : Fin (K+1)) (b : Bool) (next : Q) :
    FiniteControl (TapeState K Q) :=
  P.tapeControl.withStart (.normal (.push (suffixRegisters index) (.bit b) next))

def seekPushMap (index : Fin (K+1)) (b : Bool) (next : Q) :
    SeekState (K+1) (TapeState K Q) → TapeState K Q
  | .scan r => .normal (.seekPush r index b next)
  | .original q => q

theorem seekPush_transition (P : WordProgram K Q) (index : Fin (K+1)) (b : Bool) (next : Q)
    (q : SeekState (K+1) (TapeState K Q)) (s : Symbol) :
    P.tapeControl.transition (seekPushMap index b next q) s=
      ((seekRegister (K+1) (totalRegisters K) (seekPushContinuation P index b next)).transition q s).map
        (fun (q,w,d) => (seekPushMap index b next q,w,d)) := by
  cases q with
  | scan r =>
    rcases r with ⟨n,hn⟩
    cases n with
    | zero =>
      change P.tapeControl.transition (.normal (.push (suffixRegisters index) (.bit b) next)) s=
        ((P.tapeControl.transition (.normal (.push (suffixRegisters index) (.bit b) next)) s).map
          (fun (q,w,d) => (SeekState.original q,w,d))).map
          (fun (q,w,d) => (seekPushMap index b next q,w,d))
      cases h : P.tapeControl.transition (.normal (.push (suffixRegisters index) (.bit b) next)) s with
      | none => rfl
      | some step => rcases step with ⟨q,w,d⟩; rfl
    | succ n => cases s <;> rfl
  | original q =>
    change P.tapeControl.transition q s=
      ((P.tapeControl.transition q s).map (fun (q,w,d) => (SeekState.original q,w,d))).map
        (fun (q,w,d) => (seekPushMap index b next q,w,d))
    cases h : P.tapeControl.transition q s with
    | none => rfl
    | some step => rcases step with ⟨q,w,d⟩; rfl

theorem seekPush_run (P : WordProgram K Q) (index : Fin (K+1)) (b : Bool) (next : Q)
    (r : Fin (K+2)) (fuel : Nat) (left : List Symbol) (here : Symbol) (right : List Symbol) :
    P.tapeControl.run fuel ⟨.normal (.seekPush r index b next),left,here,right⟩=
      (seekRegister (K+1) (totalRegisters K) (seekPushContinuation P index b next)).run fuel
        ⟨.scan r,left,here,right⟩ :=
  FiniteControl.run_map _ _ (seekPushMap index b next) (seekPush_transition P index b next)
    fuel ⟨.scan r,left,here,right⟩

theorem seekPush_complete (P : WordProgram K Q) (index : Fin (K+1)) (b : Bool) (next : Q)
    (before : List (List Bool)) (bound : before.length ≤ K+1)
    (fuel : Nat) (left suffix : List Symbol) :
    P.tapeControl.run ((registerTape before).length+fuel)
      ⟨.normal (.seekPush ⟨before.length,by omega⟩ index b next),left,
        (registerTape before++suffix).headD .blank,(registerTape before++suffix).tail⟩=
    P.tapeControl.run fuel ⟨.normal (.push (suffixRegisters index) (.bit b) next),
      (registerTape before).reverse++left,suffix.headD .blank,suffix.tail⟩ := by
  rw [seekPush_run,seekRegister.complete (K+1) (totalRegisters K) (seekPushContinuation P index b next)
    before bound fuel left suffix]
  exact FiniteControl.run_withStart _ _ _ _

def seekPopContinuation (P : WordProgram K Q) (index : Fin (K+1)) (empty zero one : Q) :
    FiniteControl (TapeState K Q) :=
  P.tapeControl.withStart (.normal (.pop index empty zero one))

def seekPopMap (index : Fin (K+1)) (empty zero one : Q) :
    SeekState (K+1) (TapeState K Q) → TapeState K Q
  | .scan r => .normal (.seekPop r index empty zero one)
  | .original q => q

theorem seekPop_transition (P : WordProgram K Q) (index : Fin (K+1)) (empty zero one : Q)
    (q : SeekState (K+1) (TapeState K Q)) (s : Symbol) :
    P.tapeControl.transition (seekPopMap index empty zero one q) s=
      ((seekRegister (K+1) (totalRegisters K) (seekPopContinuation P index empty zero one)).transition q s).map
        (fun (q,w,d) => (seekPopMap index empty zero one q,w,d)) := by
  cases q with
  | scan r =>
    rcases r with ⟨n,hn⟩
    cases n with
    | zero =>
      change P.tapeControl.transition (.normal (.pop index empty zero one)) s=
        ((P.tapeControl.transition (.normal (.pop index empty zero one)) s).map
          (fun (q,w,d) => (SeekState.original q,w,d))).map
          (fun (q,w,d) => (seekPopMap index empty zero one q,w,d))
      cases h : P.tapeControl.transition (.normal (.pop index empty zero one)) s with
      | none => rfl
      | some step => rcases step with ⟨q,w,d⟩; rfl
    | succ n => cases s <;> rfl
  | original q =>
    change P.tapeControl.transition q s=
      ((P.tapeControl.transition q s).map (fun (q,w,d) => (SeekState.original q,w,d))).map
        (fun (q,w,d) => (seekPopMap index empty zero one q,w,d))
    cases h : P.tapeControl.transition q s with
    | none => rfl
    | some step => rcases step with ⟨q,w,d⟩; rfl

theorem seekPop_run (P : WordProgram K Q) (index : Fin (K+1)) (empty zero one : Q)
    (r : Fin (K+2)) (fuel : Nat) (left : List Symbol) (here : Symbol) (right : List Symbol) :
    P.tapeControl.run fuel ⟨.normal (.seekPop r index empty zero one),left,here,right⟩=
      (seekRegister (K+1) (totalRegisters K) (seekPopContinuation P index empty zero one)).run fuel
        ⟨.scan r,left,here,right⟩ :=
  FiniteControl.run_map _ _ (seekPopMap index empty zero one) (seekPop_transition P index empty zero one)
    fuel ⟨.scan r,left,here,right⟩

theorem seekPop_complete (P : WordProgram K Q) (index : Fin (K+1)) (empty zero one : Q)
    (before : List (List Bool)) (bound : before.length ≤ K+1)
    (fuel : Nat) (left suffix : List Symbol) :
    P.tapeControl.run ((registerTape before).length+fuel)
      ⟨.normal (.seekPop ⟨before.length,by omega⟩ index empty zero one),left,
        (registerTape before++suffix).headD .blank,(registerTape before++suffix).tail⟩=
    P.tapeControl.run fuel ⟨.normal (.pop index empty zero one),
      (registerTape before).reverse++left,suffix.headD .blank,suffix.tail⟩ := by
  rw [seekPop_run,seekRegister.complete (K+1) (totalRegisters K) (seekPopContinuation P index empty zero one)
    before bound fuel left suffix]
  exact FiniteControl.run_withStart _ _ _ _

end QuartetApprox.WordProgram
