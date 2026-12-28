module
public import QuartetApprox.TreeWordCorrectionStep
@[expose] public section
namespace QuartetApprox.TreeWordCorrection
open WordProgram
variable {K : Nat}

/-- Expand the fixed list into actual calls in reverse list order. -/
def nested (l : Layout K) : List (EditSource K) → (Σ Q : Type,WordProgram K Q)
  | [] => ⟨Unit,haltProgram K⟩
  | source::sources =>
    let tail := nested l sources
    let p := sequence tail.2 (stepProgram l source)
    ⟨Control p,p⟩

def clock : Nat → Nat → Nat
  | 0,_ => 1
  | r+1,S => clock r S+40*(S+1)+1

theorem clock_linear (r S : Nat) : clock r S≤(41*r+1)*(S+1) := by
  induction r with
  | zero => simp [clock]
  | succ r ih => simp only [clock]; nlinarith

theorem nested_runs (l : Layout K) (sources : List (EditSource K)) (valid : WellFormed l sources)
    (edits : List (Nat×Nat)) (x old S : Nat) (r : RegisterFile K)
    (small : WordBound S r) (query : r l.query=List.replicate x true)
    (data : SourceWords sources edits r) (location : r l.location=List.replicate old true) :
    (nested l sources).2.Runs (clock sources.length S) r (fun final =>
      final l.location=List.replicate (result x old edits) true ∧
      StreamFrame (writes l) final r ∧ WordBound S final) := by
  induction sources generalizing edits r old with
  | nil =>
    cases edits with
    | cons e es => cases data
    | nil =>
      refine ⟨⟨(),r⟩,rfl,location,?_,small⟩
      intro j _; rfl
  | cons source sources ih =>
    cases edits with
    | nil => cases data
    | cons edit edits =>
      obtain ⟨head,tail⟩ := List.forall₂_cons.mp data
      obtain ⟨r1,h1,p1⟩ := ih valid.tail edits old r small query tail location
      have q1 : r1.registers l.query=List.replicate x true := (p1.2.1 l.query valid.query_clean).trans query
      have headClean := valid.sources_clean source (by simp)
      have x1 : r1.registers source.1=List.replicate edit.1 true := (p1.2.1 source.1 headClean.1).trans head.1
      have e1 : r1.registers source.2=List.replicate edit.2 true := (p1.2.1 source.2 headClean.2).trans head.2
      have one : WellFormed l [source] := by
        refine ⟨valid.scratch_injective,valid.location_scratch,valid.query_clean,?_⟩
        intro e he
        have same := List.mem_singleton.mp he
        subst e
        exact headClean
      obtain ⟨last,h2,p2⟩ := step_runs one x edit.1 edit.2 (result x old edits) S r1.registers p1.2.2 q1 x1 e1 p1.1
      have he := sequence_eval (nested l sources).2 (stepProgram l source) _ _ _ _ _ h1 h2
      refine ⟨last.mapState .second,he,?_,?_,p2.2.2⟩
      · exact p2.1
      · intro j hj
        exact (p2.2.1 j hj).trans (p1.2.1 j hj)

theorem nested_finite (l : Layout K) (sources : List (EditSource K)) : Finite (nested l sources).1 := by
  induction sources with
  | nil => exact inferInstanceAs (Finite Unit)
  | cons source sources ih =>
    letI : Finite (nested l sources).1 := ih
    letI : Fintype (nested l sources).1 := Fintype.ofFinite _
    letI : Finite (Control (stepProgram l source)) := step_finite l source
    letI : Fintype (Control (stepProgram l source)) := Fintype.ofFinite _
    change Finite (Control (sequence (nested l sources).2 (stepProgram l source)))
    infer_instance

end QuartetApprox.TreeWordCorrection
