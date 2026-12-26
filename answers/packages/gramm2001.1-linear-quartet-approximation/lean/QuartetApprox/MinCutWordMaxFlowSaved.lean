module
public import QuartetApprox.MinCutWordMaxFlow
@[expose] public section
namespace QuartetApprox.MinCut.Word.MaxFlow
open WordProgram

def localFile {K : Nat} (slot : Fin 32 → Fin (K+1)) (r : RegisterFile K) : RegisterFile 31 := fun i => r (slot i)

theorem runs_saved {K n : Nat} (slot : Fin 32 → Fin (K+1)) (hi : Function.Injective slot)
    (positive : 0<n) (c : Flow.Capacity (Fin n)) (W S : Nat) (capacityBound : ∀ x y,c x y≤W)
    (t : Fin n) (different : (⟨0,positive⟩ : Fin n)≠t) (sourceBound : ∑ y,c ⟨0,positive⟩ y≤W)
    (r : RegisterFile K) (size : WordBound S r) (big : storageBound n W≤S)
    (hcap : r (slot 0)=capacityArray c) (hW : r (slot 5)=List.replicate W true)
    (hn : r (slot 17)=List.replicate n true) (ht : r (slot 24)=nodeWord t) :
    (program.mapRegisters slot).Runs (4000*(S+1)^5) r (fun out =>
      StreamFrame (writes.image slot) out r ∧ WordBound S out ∧
        MinimumCode c ⟨0,positive⟩ t W (localFile slot out)) := by
  obtain ⟨last,he,hp⟩ := runs_program positive c W S capacityBound t different sourceBound
    (localFile slot r) (fun i => size _) big hcap hW hn ht
  have hm := eval_mapRegisters program slot hi r (4000*(S+1)^5) ⟨program.start,localFile slot r⟩
  rw [he,Option.map_some] at hm
  have hin : Function.extend slot (localFile slot r) r=r := extend_registerFile_self slot hi r
  refine ⟨last.mapRegisters slot r,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,hin] using hm
  · intro j hj
    by_cases h : ∃ i,slot i=j
    · obtain ⟨i,rfl⟩ := h
      have hout : i∉writes := by
        intro hit
        exact hj (Finset.mem_image.mpr ⟨i,hit,rfl⟩)
      simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using hp.1 i hout
    · exact Function.extend_apply' _ _ _ h
  · intro j
    by_cases h : ∃ i,slot i=j
    · obtain ⟨i,rfl⟩ := h
      simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.2.1 i
    · simpa only [WordConfig.mapRegisters,Function.extend_apply' _ _ _ h] using size j
  · have hlocal : localFile slot (last.mapRegisters slot r).registers=last.registers := by
      funext i
      exact hi.extend_apply last.registers r i
    rw [hlocal]
    exact hp.2.2

noncomputable def programFintype : Fintype (Control program) := by
  letI : Finite (Control program) := program_finite
  exact Fintype.ofFinite _

end QuartetApprox.MinCut.Word.MaxFlow
