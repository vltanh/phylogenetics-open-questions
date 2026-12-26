module
public import QuartetApprox.TreeWordCorrectionRuns
public import QuartetApprox.TreeWordCorrectionModel
@[expose] public section
namespace QuartetApprox.TreeWordCorrection
open WordProgram
variable {K : Nat}

abbrev program (l : Layout K) (sources : List (EditSource K)) := (nested l sources).2

/-- Apply the fixed correction list with original head-wins priority.
Only the location and three scratch words may change; all edit sources,
the current label and every other caller word are preserved. -/
theorem runs_program (l : Layout K) (sources : List (EditSource K)) (valid : WellFormed l sources)
    (edits : List (Nat×Nat)) (x old S : Nat) (r : RegisterFile K)
    (small : WordBound S r) (query : r l.query=List.replicate x true)
    (data : SourceWords sources edits r) (location : r l.location=List.replicate old true) :
    (program l sources).Runs ((41*sources.length+1)*(S+1)) r (fun final =>
      final l.location=List.replicate (result x old edits) true ∧
      final l.query=r l.query ∧ SourceWords sources edits final ∧
      StreamFrame (writes l) final r ∧ WordBound S final) := by
  apply ((nested_runs l sources valid edits x old S r small query data location).mono
    (clock_linear sources.length S)).post
  intro final hp
  exact ⟨hp.1,hp.2.1 l.query valid.query_clean,data.frame valid.sources_clean hp.2.1,hp.2.1,hp.2.2⟩

theorem program_finite (l : Layout K) (sources : List (EditSource K)) : Finite (Control (program l sources)) :=
  nested_finite l sources

@[instance_reducible] noncomputable def programFintype (l : Layout K) (sources : List (EditSource K)) :
    Fintype (Control (program l sources)) := by
  letI : Finite (Control (program l sources)) := program_finite l sources
  exact Fintype.ofFinite _

end QuartetApprox.TreeWordCorrection
