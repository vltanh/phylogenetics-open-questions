module
public import QuartetApprox.MachineWordGuard
public import QuartetApprox.MachineWordRangeProgram
public import QuartetApprox.MachineWordSimple
public import QuartetApprox.MachineWordArrayGet
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat} {Q R : Type}

/-- A bounded execution of an actual concrete word program. This is proof
notation for the existing evaluator; it adds no instruction or assumption. -/
def Runs (P : WordProgram K Q) (budget : Nat) (r : RegisterFile K) (post : RegisterFile K → Prop) : Prop :=
  ∃ final : WordConfig K Q,P.eval budget ⟨P.start,r⟩=some final ∧ post final.registers

theorem Runs.mono {P : WordProgram K Q} {budget larger : Nat} {r : RegisterFile K}
    {post : RegisterFile K → Prop} (h : P.Runs budget r post) (hb : budget ≤ larger) :
    P.Runs larger r post := by
  obtain ⟨final,he,hpost⟩ := h
  have hp := P.eval_add_fuel budget (larger-budget) _ _ he
  exact ⟨final,by simpa only [Nat.add_sub_of_le hb] using hp,hpost⟩

theorem Runs.post {P : WordProgram K Q} {budget : Nat} {r : RegisterFile K}
    {post next : RegisterFile K → Prop} (h : P.Runs budget r post) (hp : ∀ r,post r → next r) :
    P.Runs budget r next := by
  obtain ⟨final,he,hpost⟩ := h
  exact ⟨final,he,hp _ hpost⟩

theorem runs_sequence (A : WordProgram K Q) (B : WordProgram K R)
    (first second : Nat) (r : RegisterFile K) (post : RegisterFile K → Prop)
    (h : A.Runs first r (fun r => B.Runs second r post)) :
    (sequence A B).Runs (first+second+1) r post := by
  obtain ⟨a,ha,b,hb,hpost⟩ := h
  exact ⟨b.mapState .second,sequence_eval A B first _ a second b ha hb,hpost⟩

theorem runs_compareGuard_yes (slot : Fin 5 → Fin (K+1)) (hi : Function.Injective slot)
    (outcome : Ordering) (yes : WordProgram K Q) (no : WordProgram K R)
    (a b : Nat) (r : RegisterFile K) (budget : Nat) (post : RegisterFile K → Prop)
    (ha : r (slot 0)=List.replicate a true) (hb : r (slot 1)=List.replicate b true)
    (hflag : compareTerminal slot (.second (.second (UnaryCompare.result a b)))=some outcome)
    (he : yes.Runs budget (UnaryCompare.compareRegisters slot a b r) post) :
    (compareGuard slot outcome yes no).Runs
      (((r (slot 2)).length+(r (slot 3)).length+(r (slot 4)).length+7*a+7*b+2*min a b+25)+budget+1) r post := by
  obtain ⟨final,he,hpost⟩ := he
  exact ⟨_,compareGuard_yes slot hi outcome yes no a b r ha hb hflag budget final he,hpost⟩

theorem runs_compareGuard_no (slot : Fin 5 → Fin (K+1)) (hi : Function.Injective slot)
    (outcome : Ordering) (yes : WordProgram K Q) (no : WordProgram K R)
    (a b : Nat) (r : RegisterFile K) (budget : Nat) (post : RegisterFile K → Prop)
    (ha : r (slot 0)=List.replicate a true) (hb : r (slot 1)=List.replicate b true)
    (hflag : compareTerminal slot (.second (.second (UnaryCompare.result a b)))≠some outcome)
    (he : no.Runs budget (UnaryCompare.compareRegisters slot a b r) post) :
    (compareGuard slot outcome yes no).Runs
      (((r (slot 2)).length+(r (slot 3)).length+(r (slot 4)).length+7*a+7*b+2*min a b+25)+budget+1) r post := by
  obtain ⟨final,he,hpost⟩ := he
  exact ⟨_,compareGuard_no slot hi outcome yes no a b r ha hb hflag budget final he,hpost⟩

theorem compareClock_local (slot : Fin 5 → Fin (K+1)) (a b N : Nat) (r : RegisterFile K)
    (h2 : (r (slot 2)).length ≤ N) (h3 : (r (slot 3)).length ≤ N)
    (h4 : (r (slot 4)).length ≤ N) (ha : a ≤ N) (hb : b ≤ N) :
    (r (slot 2)).length+(r (slot 3)).length+(r (slot 4)).length+7*a+7*b+2*min a b+25 ≤ 25*(N+1) := by
  omega

end QuartetApprox.WordProgram
