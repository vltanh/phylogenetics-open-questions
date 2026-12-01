module
public import QuartetApprox.TreeWordVertexData
@[expose] public section
namespace QuartetApprox.TreeWordVertexLoops
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def slot : Fin 3 → Fin 32 := ![19,21,25]
def loop := rangeProgram TreeWordVertexFrame.program slot 1
def writes := streamMutable TreeWordVertexFrame.writes slot 1
def program := sequence (WordPush.program (20 : Fin 32) false) loop
def loopClock (S : Nat) := S*(70*(S+1)+15)+16
def clock (S : Nat) := 110*(S+1)^2

theorem loop_runs (n S : Nat) (classes : List (Fin 3)) (length : classes.length=n) (nS : n ≤ S)
    (suffix : List (Fin 3)) (reference : RegisterFile 31)
    (array : reference 15=encodeWords (TreeWordClassAt.words classes))
    (small : StreamSmall S (18 : Fin 32) 20 reference) (hn : reference 19=unary n)
    (source : reference 18=tagStream suffix) :
    loop.Runs (loopClock S) reference
      (StreamPost n S (18 : Fin 32) 20 (TreeWordVertexData.emits classes)
        suffix reference writes 1 21 25) := by
  let groups := fun _ : Nat => ([] : List (Fin 3))
  have hnil : (List.range n).flatMap groups=[] :=
    List.flatMap_eq_nil_iff.mpr (by intro i hi; rfl)
  have hgroup : ∀ current : Nat,current<n → ∀ r : RegisterFile 31,
      StreamFrame (streamMutable TreeWordVertexFrame.writes slot 1) r reference → StreamSmall S (18 : Fin 32) 20 r →
      r (slot 0)=unary n → r 1=unary current → ∀ tail : List (Fin 3),
      r 18=tagStream (groups current++tail) →
      TreeWordVertexFrame.program.Runs (70*(S+1)) r
        (fun final => StreamFrame TreeWordVertexFrame.writes final r ∧ StreamSmall S (18 : Fin 32) 20 final ∧
          final 18=tagStream tail ∧ final 20=(TreeWordVertexData.emits classes current).reverse++r 20) := by
    intro current hc r hf hs hnCurrent hcurrent tail hsource
    have hbound : current<classes.length := by omega
    have hr := TreeWordVertexFrame.runs classes current hbound S r hs ((hf 15 (by decide)).trans array) hcurrent
    exact hr.post (by
      intro final hp
      refine ⟨hp.1,hp.2.1,?_,?_⟩
      · exact hp.2.2.1.trans (by simpa only [groups,List.nil_append] using hsource)
      · simpa only [TreeWordVertexData.emits,List.getD_eq_getElem classes 2 hbound] using hp.2.2.2)
  have hr := streamLoop_runs TreeWordVertexFrame.program (18 : Fin 32) 20 slot (by decide) 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) TreeWordVertexFrame.writes (by decide) (by decide) (by decide) (by decide)
    n S (70*(S+1)) nS groups (TreeWordVertexData.emits classes) suffix reference hn small (by
      simpa only [AnchorInputMachine.groupValues,List.drop_zero,hnil,List.nil_append] using source) hgroup
  exact hr

/-- Enumerate real labels in increasing order and prepend the unique
marker0. The literal stream is the canonical sorted vertex encoding. -/
theorem vertices_runs (n S : Nat) (classes : List (Fin 3)) (length : classes.length=n) (nS : n ≤ S)
    (suffix : List (Fin 3)) (r : RegisterFile 31)
    (array : r 15=encodeWords (TreeWordClassAt.words classes))
    (small : StreamSmall S (18 : Fin 32) 20 r) (hn : r 19=unary n)
    (source : r 18=tagStream suffix) (empty : r 20=[]) :
    program.Runs (clock S) r (fun final => StreamFrame writes final r ∧
      StreamSmall S (18 : Fin 32) 20 final ∧ final 18=r 18 ∧
      final 20=(encodeWords ((TreeWordVertexData.vertices n classes).map unary)).reverse) := by
  let r0 := Function.update r (20 : Fin 32) [false]
  have hp : (WordPush.program (20 : Fin 32) false).eval 2 ⟨false,r⟩=some ⟨true,r0⟩ := by
    simpa only [r0,empty] using WordPush.eval_push (20 : Fin 32) false r
  have hsmall : StreamSmall S (18 : Fin 32) 20 r0 := by
    intro j h18 h20
    simpa only [r0,Function.update_of_ne h20] using small j h18 h20
  have hr := loop_runs n S classes length nS suffix r0
    (by simpa [r0,Function.update] using array) hsmall
    (by simpa [r0,Function.update] using hn) (by simpa [r0,Function.update] using source)
  obtain ⟨final,he,hpost⟩ := hr
  have h := sequence_eval (WordPush.program (20 : Fin 32) false) loop _ _ _ _ _ hp he
  have hrun : program.Runs (2+loopClock S+1) r (fun final => StreamFrame writes final r ∧
      StreamSmall S (18 : Fin 32) 20 final ∧ final 18=r 18 ∧
      final 20=(encodeWords ((TreeWordVertexData.vertices n classes).map unary)).reverse) := by
    refine ⟨final.mapState .second,?_,?_,hpost.2.1,hpost.2.2.1.trans source.symm,?_⟩
    · rw [show program.start=.first false from rfl]
      simpa only [program,WordConfig.mapState] using h
    · intro j hj
      have h20 : j≠20 := by intro h; subst j; exact hj (by decide)
      simpa only [r0,Function.update_of_ne h20,WordConfig.mapState] using hpost.1 j hj
    · have hacc : final.registers 20=((List.range n).flatMap (TreeWordVertexData.emits classes)).reverse++[false] := by
        simpa only [r0,Function.update_self] using hpost.2.2.2.1
      simpa only [TreeWordVertexData.vertices_bytes,WordConfig.mapState] using hacc
  exact hrun.mono (by dsimp only [clock,loopClock]; nlinarith [Nat.zero_le (S*S)])

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.TreeWordVertexLoops
