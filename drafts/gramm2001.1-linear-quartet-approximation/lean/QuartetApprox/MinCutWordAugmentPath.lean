module
public import QuartetApprox.MinCutWordAugmentPathRun
@[expose] public section
namespace QuartetApprox.MinCut.Word.AugmentPath
open WordProgram

/-- Uniform finite-control augmentation of the actual saved reverse
residual path. Registers0/11 contain the offset-flow matrix/path code.
The final matrix is exactly the source algorithm's signed augmentation. -/
theorem program_runs {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n)) (W S : Nat)
    (capBound : ∀ u v,c u v≤W) (skew : ∀ u v,f u v= -f v u) (bound : ∀ u v,f u v≤(c u v : Int))
    (s t : Fin n) (p : List (Fin n)) (path : Flow.ResidualPath c f s t p)
    (storage : storageBound n W≤S) (r : RegisterFile 11) (small : WordBound S r)
    (matrix : r 0=flowArray W f) (source : r 11=pathWord p) :
    program.Runs (1000*(S+1)^2) r (fun final =>
      final 0=flowArray W (Flow.augment f p) ∧ final 11=[] ∧ WordBound S final) := by
  cases p with
  | nil => have head := (Flow.residualPath_endpoint c f s t [] path).1; simp at head
  | cons y rest =>
    have ht : y=t := by simpa using (Flow.residualPath_endpoint c f s t (y::rest) path).1
    subst y
    have input : r (readHeadSlots 0)=encodeWord (nodeWord t)++pathWord rest := by
      simpa only [readHeadSlots,Matrix.cons_val,pathWord,List.map_cons,encodeWords_cons] using source
    obtain ⟨first,hfirst,hp⟩ := AugmentRead.read_runs readHeadSlots readHeadSlots_injective
      (nodeWord t) (pathWord rest) r S small input
    have firstMatrix : first.registers 0=flowArray W f := (hp.2.2.1 0 (by decide) (by decide)).trans matrix
    have firstCurrent : first.registers 2=nodeWord t := by
      simpa [readHeadSlots,nodeWord] using hp.2.1
    obtain ⟨last,hlast,hq⟩ := loop_runs c W S capBound storage s t (t::rest) f skew bound path
      first.registers hp.2.2.2 firstMatrix firstCurrent hp.1
    have hall := sequence_eval readHead loopProgram _ _ _ _ _ hfirst hlast
    have hr : program.Runs (5*(S+1)+(600*(S+1)*(t::rest).length+2)+1) r
        (fun final => final 0=flowArray W (Flow.augment f (t::rest)) ∧ final 11=[] ∧ WordBound S final) := by
      refine ⟨last.mapState .second,?_,hq⟩
      simpa only [program,readHead,WordProgram.sequence,WordConfig.mapState] using hall
    apply hr.mono
    have length : (t::rest).length≤n := by simpa using Flow.residualPath_length c f s t _ path
    have hn : n≤S := (storageBound_basics n W).1.trans storage
    have product := Nat.mul_le_mul_left (600*(S+1)) (length.trans hn)
    nlinarith

noncomputable def programFintype : Fintype (Control program) := by
  letI : Finite (Control program) := program_finite
  exact Fintype.ofFinite _

theorem program_runs_saved {K n : Nat} (slot : Fin 12 → Fin (K+1)) (hi : Function.Injective slot)
    (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n)) (W S : Nat)
    (capBound : ∀ u v,c u v≤W) (skew : ∀ u v,f u v= -f v u) (bound : ∀ u v,f u v≤(c u v : Int))
    (s t : Fin n) (p : List (Fin n)) (path : Flow.ResidualPath c f s t p)
    (storage : storageBound n W≤S) (r : RegisterFile K) (small : ∀ i : Fin 12,(r (slot i)).length≤S)
    (matrix : r (slot 0)=flowArray W f) (source : r (slot 11)=pathWord p) :
    (program.mapRegisters slot).Runs (1000*(S+1)^2) r (fun final =>
      final (slot 0)=flowArray W (Flow.augment f p) ∧ final (slot 11)=[] ∧
      (∀ i : Fin 12,(final (slot i)).length≤S) ∧
      ∀ j : Fin (K+1),(¬∃ i,slot i=j) → final j=r j) := by
  let localFile : RegisterFile 11 := fun i => r (slot i)
  obtain ⟨final,he,hpost⟩ := program_runs c f W S capBound skew bound s t p path storage localFile small matrix source
  have hp := eval_mapRegisters program slot hi r (1000*(S+1)^2) ⟨program.start,localFile⟩
  rw [he,Option.map_some] at hp
  have embedded : Function.extend slot localFile r=r := extend_registerFile_self slot hi r
  refine ⟨final.mapRegisters slot r,?_,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,embedded] using hp
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.1
  · intro i
    simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2 i
  · intro j hj
    exact Function.extend_apply' final.registers r j hj

end QuartetApprox.MinCut.Word.AugmentPath
