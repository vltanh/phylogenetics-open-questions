module
public import QuartetApprox.MinCutWordLocalCut
@[expose] public section
namespace QuartetApprox.MinCut.Word.LocalCut
open WordProgram

def localFile {K : Nat} (slot : Fin 48 → Fin (K+1)) (r : RegisterFile K) : RegisterFile 47 := fun i => r (slot i)

theorem runs_saved {K : Nat} (slot : Fin 48 → Fin (K+1)) (hi : Function.Injective slot)
    (vs : List Nat) (nodup : vs.Nodup) (qs : List (Request Nat)) (large : 2≤vs.length)
    (S : Nat) (r : RegisterFile K) (size : WordBound S r)
    (source : r (slot 40)=LocalBounds.inputWord vs qs)
    (big : storageBound vs.length (LocalBounds.weightBudget vs qs)≤S) :
    (program.mapRegisters slot).Runs (9000*(S+1)^6) r (fun out => WordBound S out ∧
      Post vs qs large S (localFile slot r) (localFile slot out) ∧
      ∀ j,(¬∃ i,slot i=j) → out j=r j) := by
  obtain ⟨last,he,hp⟩ := runs_program vs nodup qs large S (localFile slot r) (fun i => size _) source big
  have hm := eval_mapRegisters program slot hi r (9000*(S+1)^6) ⟨program.start,localFile slot r⟩
  rw [he,Option.map_some] at hm
  have hin : Function.extend slot (localFile slot r) r=r := extend_registerFile_self slot hi r
  have hlocal : localFile slot (last.mapRegisters slot r).registers=last.registers := by
    funext i
    exact hi.extend_apply last.registers r i
  refine ⟨last.mapRegisters slot r,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,hin] using hm
  · intro j
    by_cases h : ∃ i,slot i=j
    · obtain ⟨i,rfl⟩ := h
      simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.2.1 i
    · simpa only [WordConfig.mapRegisters,Function.extend_apply' _ _ _ h] using size j
  · rw [hlocal]
    exact hp
  · intro j hj
    exact Function.extend_apply' _ _ _ hj

noncomputable def programFintype : Fintype (Control program) := by
  letI : Finite (Control program) := program_finite
  exact Fintype.ofFinite _

end QuartetApprox.MinCut.Word.LocalCut
