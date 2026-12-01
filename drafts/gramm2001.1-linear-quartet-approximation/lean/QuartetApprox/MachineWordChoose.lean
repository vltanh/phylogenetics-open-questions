module
public import QuartetApprox.MachineWordFamily
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat} {Q R : Type}

def haltProgram (K : Nat) : WordProgram K Unit := ⟨(),fun _ => .halt⟩

theorem haltProgram_eval (r : RegisterFile K) :
    (haltProgram K).eval 1 ⟨(),r⟩=some ⟨(),r⟩ := rfl

/-- Choose between concrete finite programs by one finite control bit.
Both sets of instructions remain present in a fixed finite controller. -/
def chooseProgram (A : WordProgram K Q) (B : WordProgram K R) (which : Bool) :
    WordProgram K (Q ⊕ R) where
  start := if which then .inl A.start else .inr B.start
  code q := match q with
    | .inl q => (A.code q).mapState Sum.inl
    | .inr r => (B.code r).mapState Sum.inr

theorem chooseProgram_eval_left (A : WordProgram K Q) (B : WordProgram K R)
    (which : Bool) (fuel : Nat) (c : WordConfig K Q) :
    (chooseProgram A B which).eval fuel (c.mapState Sum.inl)=
      (A.eval fuel c).map (WordConfig.mapState Sum.inl) :=
  eval_mapState A (chooseProgram A B which) Sum.inl (fun _ => rfl) fuel c

theorem chooseProgram_eval_right (A : WordProgram K Q) (B : WordProgram K R)
    (which : Bool) (fuel : Nat) (c : WordConfig K R) :
    (chooseProgram A B which).eval fuel (c.mapState Sum.inr)=
      (B.eval fuel c).map (WordConfig.mapState Sum.inr) :=
  eval_mapState B (chooseProgram A B which) Sum.inr (fun _ => rfl) fuel c

end QuartetApprox.WordProgram
