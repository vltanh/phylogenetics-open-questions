module
public import QuartetApprox.MinCutWordAugmentPathDefs
@[expose] public section
namespace QuartetApprox.MinCut.Word.AugmentPath
open WordProgram

theorem body_runs {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n)) (W S : Nat)
    (capBound : ∀ u v,c u v≤W) (skew : ∀ u v,f u v= -f v u) (bound : ∀ u v,f u v≤(c u v : Int))
    (x y : Fin n) (p : List (Fin n)) (hne : x≠y) (positive : 0<Flow.residual c f x y)
    (storage : storageBound n W≤S) (r : RegisterFile 11) (small : WordBound S r)
    (matrix : r 0=flowArray W f) (current : r 2=nodeWord y) (path : r 11=pathWord (x::p)) :
    body.Runs (520*(S+1)) r (fun final =>
      final 0=flowArray W (Flow.edgeUpdate f x y) ∧ final 2=nodeWord x ∧
      final 11=pathWord p ∧ WordBound S final) := by
  have hpath : r (readNextSlots 0)=encodeWord (nodeWord x)++pathWord p := by
    simpa only [readNextSlots,Matrix.cons_val,pathWord,List.map_cons,encodeWords_cons] using path
  obtain ⟨first,hfirst,hp⟩ := AugmentRead.read_runs readNextSlots readNextSlots_injective
    (nodeWord x) (pathWord p) r S small hpath
  have hx : first.registers 1=nodeWord x := by
    simpa [readNextSlots,nodeWord] using hp.2.1
  have hy : first.registers 2=nodeWord y := (hp.2.2.1 2 (by decide) (by decide)).trans current
  have hm : first.registers 0=flowArray W f := (hp.2.2.1 0 (by decide) (by decide)).trans matrix
  obtain ⟨second,hsecond,hq⟩ := AugmentEdge.edge_runs_saved edgeSlots edgeSlots_injective c f W S
    capBound skew bound x y hne positive storage first.registers (fun i => hp.2.2.2 (edgeSlots i)) hm hx hy
  have outside : ¬∃ i∈AugmentEdge.writes,edgeSlots i=(11 : Fin 12) := by
    rintro ⟨i,hi,he⟩
    have hv := congrArg (fun i : Fin 12 => i.val) he
    dsimp [edgeSlots] at hv
    omega
  have hqpath : second.registers 11=pathWord p := (hq.2.1 11 outside).trans hp.1
  have hqx : second.registers 1=nodeWord x := (hq.2.1 1 (by
    rintro ⟨i,hi,he⟩
    have hv : i=(1 : Fin 11) := Fin.ext (congrArg (fun j : Fin 12 => j.val) he)
    subst i
    simp [AugmentEdge.writes,AugmentCounter.writes] at hi)).trans hx
  have b2 : WordBound S second.registers := by
    intro j
    by_cases hj : j.val<11
    · let i : Fin 11 := ⟨j.val,hj⟩
      have he : edgeSlots i=j := Fin.ext rfl
      rw [← he]
      exact hq.2.2 i
    · have he : j=(11 : Fin 12) := Fin.ext (by change j.val=11; omega)
      subst j
      rw [hq.2.1 11 outside]
      exact hp.2.2.2 11
  have hcopy := copyProgram_eval copyNextSlots copyNextSlots_injective second.registers
  let out := copyRegisters copyNextSlots second.registers
  have hlast := sequence_eval edgeProgram copyNext _ _ _ _ _ hsecond hcopy
  have hall := sequence_eval readNext (sequence edgeProgram copyNext) _ _ _ _ _ hfirst hlast
  have hr : body.Runs (5*(S+1)+(500*(S+1)+
      ((second.registers 2).length+(second.registers 10).length+7*(second.registers 1).length+10)+1)+1) r
      (fun final => final 0=flowArray W (Flow.edgeUpdate f x y) ∧ final 2=nodeWord x ∧
        final 11=pathWord p ∧ WordBound S final) := by
    refine ⟨(⟨.second (.second .halt),out⟩ : WordConfig 11 (Control copyNext)).mapState
      (fun q => SequenceState.second (SequenceState.second q)),?_,?_,?_,?_,?_⟩
    · simpa only [body,readNext,copyNext,copyNextSlots,Matrix.cons_val,WordProgram.sequence,WordConfig.mapState,out] using hall
    · exact (copyRegisters_frame copyNextSlots _ 0 (by decide) (by decide)).trans hq.1
    · exact (copyRegisters_target copyNextSlots _).trans hqx
    · exact (copyRegisters_frame copyNextSlots _ 11 (by decide) (by decide)).trans hqpath
    · exact AugmentMatrix.copy_bound copyNextSlots second.registers S b2
  exact hr.mono (by have h1 := b2 1; have h2 := b2 2; have h10 := b2 10; omega)

end QuartetApprox.MinCut.Word.AugmentPath
