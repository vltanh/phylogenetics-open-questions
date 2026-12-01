module
public import QuartetApprox.MinCutWordCapacityParse
public import QuartetApprox.MinCutWordCapacityPair
@[expose] public section
namespace QuartetApprox.MinCut.Word.CapacityBody
open WordProgram
set_option maxRecDepth 4000

def program := sequence CapacityParse.program CapacityPair.program

theorem program_runs (q : Request Nat) (qs : List (Request Nat)) (S a b acc : Nat)
    (r : RegisterFile 15) (small : WordBound S r)
    (ha : r 0=List.replicate a true) (hb : r 1=List.replicate b true)
    (hacc : r 3=List.replicate acc true) (source : r 4=Capacity.requestsWord (q::qs))
    (size : acc+2*q.weight≤S) :
    program.Runs (220*(S+1)) r (fun final => final 0=r 0 ∧ final 1=r 1 ∧ final 2=r 2 ∧
      final 3=List.replicate (acc+Flow.singleCapacity q a b) true ∧ final 4=Capacity.requestsWord qs ∧ WordBound S final) := by
  obtain ⟨first,hfirst,hp⟩ := CapacityParse.program_runs q qs S r small source
  have h0 : first.registers 0=List.replicate a true := (hp.2.2.2.2.2.1 0 (by decide)).trans ha
  have h1 : first.registers 1=List.replicate b true := (hp.2.2.2.2.2.1 1 (by decide)).trans hb
  have h3 : first.registers 3=List.replicate acc true := (hp.2.2.2.2.2.1 3 (by decide)).trans hacc
  obtain ⟨last,hlast,hq⟩ := CapacityPair.program_runs q S a b acc first.registers hp.2.2.2.2.2.2 h0 h1
    hp.2.1 hp.2.2.1 hp.2.2.2.2.1 h3 size
  have saved (j : Fin 16) (hj : j∉CapacityGate.work) (h3 : j≠3) : last.registers j=first.registers j := by
    simpa only [CapacityGate.setAcc,Function.update_of_ne h3] using hq.1 j hj
  have hall := sequence_eval CapacityParse.program CapacityPair.program _ _ _ _ _ hfirst hlast
  have hr : program.Runs (40*(S+1)+170*(S+1)+1) r (fun final =>
      final 0=r 0 ∧ final 1=r 1 ∧ final 2=r 2 ∧ final 3=List.replicate (acc+Flow.singleCapacity q a b) true ∧
      final 4=Capacity.requestsWord qs ∧ WordBound S final) := by
    refine ⟨last.mapState .second,?_,?_,?_,?_,?_,?_,hq.2⟩
    · simpa only [program,WordProgram.sequence,WordConfig.mapState] using hall
    · exact (saved 0 (by decide) (by decide)).trans (hp.2.2.2.2.2.1 0 (by decide))
    · exact (saved 1 (by decide) (by decide)).trans (hp.2.2.2.2.2.1 1 (by decide))
    · exact (saved 2 (by decide) (by decide)).trans (hp.2.2.2.2.2.1 2 (by decide))
    · simpa only [WordConfig.mapState,CapacityGate.setAcc,Function.update_self] using hq.1 3 (by decide)
    · exact (saved 4 (by decide) (by decide)).trans hp.1
  exact hr.mono (by omega)

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.MinCut.Word.CapacityBody
