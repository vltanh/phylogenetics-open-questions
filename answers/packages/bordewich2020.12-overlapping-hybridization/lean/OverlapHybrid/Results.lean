module

public import OverlapHybrid.NetworkSize
import all OverlapHybrid.Defs

public noncomputable section

namespace OverlapHybrid

theorem constructive_decides {p : Profile → ℕ → ℕ} (h : FPTBuild p) : FPT p := by
  obtain ⟨M,f,c,hM,hf,hr⟩ := h
  refine ⟨M,f,c,hM,hf,?_⟩
  intro P k hP
  obtain ⟨a,o,hs,ha,_⟩ := hr P k hP
  exact ⟨a,o,hs,ha⟩

end OverlapHybrid
