module
public import QuartetApprox.MachineWordBranch
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat} {Q : Type} {R : Q → Type}

/-- Put a finite family of concrete programs in a common finite control
type. This supports conditional branches with different internal states. -/
def family (P : ∀ q,WordProgram K (R q)) (q : Q) : WordProgram K (Sigma R) where
  start := ⟨q,(P q).start⟩
  code s := ((P s.1).code s.2).mapState (Sigma.mk s.1)

theorem family_eval (P : ∀ q,WordProgram K (R q)) (q : Q)
    (fuel : Nat) (c : WordConfig K (R q)) :
    (family P q).eval fuel (c.mapState (Sigma.mk q))=
      ((P q).eval fuel c).map (WordConfig.mapState (Sigma.mk q)) := by
  apply eval_mapState
  intro s
  rfl

end QuartetApprox.WordProgram
