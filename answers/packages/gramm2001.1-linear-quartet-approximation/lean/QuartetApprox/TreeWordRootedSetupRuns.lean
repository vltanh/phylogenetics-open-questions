module
public import QuartetApprox.TreeWordRootedSetupPrepare
@[expose] public section
namespace QuartetApprox.TreeWordRootedSetup
open WordProgram TreeWordClasses
open TreeWordRelabel (unary)
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

theorem constants_runs {K b : Nat} (l : Layout K b) (Ereg : Fin (K+1)) (E S : Nat)
    (twoS : 2≤S) (edgeS : E≤S) (r : RegisterFile K) (small : WordBound S r) :
    (constants l Ereg E).Runs (30*(S+1)+2) r (fun final =>
      final=constantRegisters l Ereg E r ∧ WordBound S final) := by
  obtain ⟨a,ha,haeq,hasmall⟩ := TreeWordWriteUnary.runs_write 2 1 l.one S twoS r small
  obtain ⟨c,hc,hceq,hcsmall⟩ := TreeWordWriteUnary.runs_write 2 2 l.two S twoS a.registers hasmall
  obtain ⟨d,hd,hdeq,hdsmall⟩ := TreeWordWriteUnary.runs_write E ⟨E,by omega⟩ Ereg S edgeS c.registers hcsmall
  have htail := sequence_eval (TreeWordWriteUnary.program 2 2 l.two)
    (TreeWordWriteUnary.program E ⟨E,by omega⟩ Ereg) _ _ _ _ _ hc hd
  have hall := sequence_eval (TreeWordWriteUnary.program 2 1 l.one)
    (sequence (TreeWordWriteUnary.program 2 2 l.two) (TreeWordWriteUnary.program E ⟨E,by omega⟩ Ereg))
    _ _ _ _ _ ha htail
  rw [show 10*(S+1)+(10*(S+1)+10*(S+1)+1)+1=30*(S+1)+2 by omega] at hall
  refine ⟨_,hall,?_,hdsmall⟩
  change d.registers=constantRegisters l Ereg E r
  rw [hdeq,hceq,haeq]
  rfl

theorem constants_frame {K b : Nat} (l : Layout K b) (Ereg : Fin (K+1)) (E : Nat)
    (r : RegisterFile K) (j : Fin (K+1)) (h1 : j≠l.one) (h2 : j≠l.two) (hE : j≠Ereg) :
    constantRegisters l Ereg E r j=r j := by
  simp only [constantRegisters,Function.update_of_ne h1,Function.update_of_ne h2,Function.update_of_ne hE]

theorem runs_file {K b : Nat} (l : Layout K b) (h : WellFormed l)
    (loop : Fin 3 → Fin (K+1)) (g : LoopWellFormed l loop) (Ereg : Fin (K+1))
    (E n S : Nat) (data : Profile) (r : RegisterFile K) (small : WordBound S r)
    (input : r (l.slot 0)=inputCode 3 n data) (inputSize : (inputCode 3 n data).length≤S)
    (bS : b≤S) (edgeS : E≤S) (twoS : 2≤S) :
    (program l loop Ereg E).Runs (clock b S) r (fun final =>
      final=seedRegisters l (List.finRange b) (constantRegisters l Ereg E (preparedRegisters l loop r n data)) ∧
      WordBound S final) := by
  have first := prepare_runs l h loop g n S data r small input inputSize
  have all := runs_sequence (prepare l loop) (sequence (constants l Ereg E) (seedProgram l))
    (40*(S+1)) ((30*(S+1)+2)+(b*(10*(S+1)+1)+1)+1) r
    (fun final => final=seedRegisters l (List.finRange b) (constantRegisters l Ereg E (preparedRegisters l loop r n data)) ∧
      WordBound S final) (first.post (fun middle hm => by
        rcases hm with ⟨rfl,hsmall⟩
        have second := constants_runs l Ereg E S twoS edgeS _ hsmall
        exact runs_sequence (constants l Ereg E) (seedProgram l) (30*(S+1)+2) (b*(10*(S+1)+1)+1) _ _
          (second.post (fun mid hm => by
            rcases hm with ⟨rfl,hbound⟩
            exact seeds_runs l S bS _ hbound))))
  exact all.mono (by unfold clock; nlinarith [Nat.zero_le (b*S)])

end QuartetApprox.TreeWordRootedSetup
