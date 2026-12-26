module
public import QuartetApprox.TreeWordCorrectionLayout
@[expose] public section
namespace QuartetApprox.TreeWordCorrection
open WordProgram
variable {K : Nat}

private theorem copy_runs_exact (slot : Fin 3 → Fin (K+1)) (hi : Function.Injective slot)
    (S : Nat) (r : RegisterFile K) (small : WordBound S r) :
    (copyProgram slot).Runs (10*(S+1)) r (fun final => final=copyRegisters slot r) := by
  have h : (copyProgram slot).Runs ((r (slot 1)).length+(r (slot 2)).length+7*(r (slot 0)).length+10) r
      (fun final => final=copyRegisters slot r) := ⟨_,copyProgram_eval slot hi r,rfl⟩
  exact h.mono (by have a := small (slot 0); have b := small (slot 1); have c := small (slot 2); omega)

theorem step_runs_exact {l : Layout K} {source : EditSource K} (h : WellFormed l [source])
    (x y S : Nat) (r : RegisterFile K) (small : WordBound S r)
    (query : r l.query=List.replicate x true) (sourceX : r source.1=List.replicate y true) :
    (stepProgram l source).Runs (40*(S+1)) r (fun final => final=output l source x y r) := by
  by_cases sameRegister : l.query=source.1
  · have copied : (copyProgram (copySlots l source)).Runs (10*(S+1)) r (fun final => final=output l source x y r) :=
      (copy_runs_exact (copySlots l source) (copySlots_injective h) S r small).post
        (fun final he => by simpa only [output,sameRegister,ite_true] using he)
    obtain ⟨last,he,hp⟩ := copied.mono (show 10*(S+1)≤40*(S+1) by omega)
    have chosen := chooseProgram_eval_left (copyProgram (copySlots l source)) (comparedStep l source)
      (decide (l.query=source.1)) (40*(S+1)) ⟨(copyProgram (copySlots l source)).start,r⟩
    rw [he,Option.map_some] at chosen
    refine ⟨last.mapState Sum.inl,?_,hp⟩
    simpa only [stepProgram,chooseProgram,show decide (l.query=source.1)=true by simp [sameRegister],ite_true,WordConfig.mapState] using chosen
  · let out := UnaryCompare.compareRegisters (compareSlots l source) x y r
    have hx : x≤S := by simpa only [query,List.length_replicate] using small l.query
    have hy : y≤S := by simpa only [sourceX,List.length_replicate] using small source.1
    have outBound : WordBound S out := compareRegisters_size (compareSlots l source) x y S r small hx hy
    have hc := compareClock_linear (compareSlots l source) x y S r small query sourceX
    have guarded : (comparedStep l source).Runs (40*(S+1)) r (fun final => final=output l source x y r) := by
      by_cases equal : x=y
      · have copied : (copyProgram (copySlots l source)).Runs (10*(S+1)) out (fun final => final=output l source x y r) :=
          (copy_runs_exact (copySlots l source) (copySlots_injective h) S out outBound).post
            (fun final he => by simpa only [output,sameRegister,ite_false,equal,ite_true,out] using he)
        have run := runs_compareGuard_yes (compareSlots l source) (compareSlots_injective h sameRegister) .eq
          (copyProgram (copySlots l source)) (haltProgram K) x y r (10*(S+1)) _ query sourceX
          ((compareTerminal_eq _ x y).mpr equal) copied
        exact run.mono (larger := 40*(S+1)) (by omega)
      · have halted : (haltProgram K).Runs 1 out (fun final => final=output l source x y r) := by
          refine ⟨⟨(),out⟩,rfl,?_⟩
          simp only [output,sameRegister,ite_false,equal,out]
        have run := runs_compareGuard_no (compareSlots l source) (compareSlots_injective h sameRegister) .eq
          (copyProgram (copySlots l source)) (haltProgram K) x y r 1 _ query sourceX
          (fun eq => equal ((compareTerminal_eq _ x y).mp eq)) halted
        exact run.mono (larger := 40*(S+1)) (by omega)
    obtain ⟨last,he,hp⟩ := guarded
    have chosen := chooseProgram_eval_right (copyProgram (copySlots l source)) (comparedStep l source)
      (decide (l.query=source.1)) (40*(S+1)) ⟨(comparedStep l source).start,r⟩
    rw [he,Option.map_some] at chosen
    refine ⟨last.mapState Sum.inr,?_,hp⟩
    simpa only [stepProgram,chooseProgram,show decide (l.query=source.1)=false by simp [sameRegister],Bool.false_eq_true,ite_false,WordConfig.mapState] using chosen

/-- One literal correction compares actual unary labels and copies the
saved edge ID exactly when they match. Every source word remains intact. -/
theorem step_runs {l : Layout K} {source : EditSource K} (h : WellFormed l [source])
    (x y e old S : Nat) (r : RegisterFile K) (small : WordBound S r)
    (query : r l.query=List.replicate x true) (sourceX : r source.1=List.replicate y true)
    (edge : r source.2=List.replicate e true) (location : r l.location=List.replicate old true) :
    (stepProgram l source).Runs (40*(S+1)) r (fun final =>
      final l.location=List.replicate (if x=y then e else old) true ∧
      StreamFrame (writes l) final r ∧ WordBound S final) := by
  apply (step_runs_exact h x y S r small query sourceX).post
  intro final he
  rw [he]
  exact ⟨output_location h x y e old r query sourceX edge location,
    output_frame l source x y r,output_bound l source x y S r small query sourceX⟩

theorem step_finite (l : Layout K) (source : EditSource K) : Finite (Control (stepProgram l source)) := by infer_instance

end QuartetApprox.TreeWordCorrection
