module

public import AnchoredCycle.ForcedDefs
public import AnchoredCycle.Inference

@[expose] public section

namespace AnchoredCycle.Window

open Finset
open scoped Classical
variable {α : Type*} [LinearOrder α] {U : Finset α} {F G : Finset (Qnet α)}
  {t : Search.Plan (Finset α)} {x : Finset α → Qnet α} {q : Qnet α}

theorem rows_candidates (h : Complete U x) : rows U x ⊆ candidates U := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
  exact mem_biUnion.mpr ⟨p, hp, List.mem_toFinset.mpr (h.1 p hp)⟩

/-- `thm:closure` Membership is consequence in all dense completions. -/
theorem mem_closure (h : Possible U F) : q ∈ closure U F ↔ Forced U F q := by
  obtain ⟨x, hx⟩ := h
  exact ⟨fun hh => (mem_filter.mp hh).2,
    fun hh => mem_filter.mpr ⟨rows_candidates hx.1 (hh x hx), hh⟩⟩

/-- `thm:closure` The closure retains its input. -/
theorem closure_contains (h : Possible U F) : F ⊆ closure U F :=
  fun _ hq => (mem_closure h).mpr (fun _ hx => hx.2 hq)

/-- `thm:closure` Adding observations preserves every consequence. -/
theorem closure_mono (h : F ⊆ G) : closure U F ⊆ closure U G := by
  intro q hq
  obtain ⟨hc, hh⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hc, fun y hy => hh y ⟨hy.1, h.trans hy.2⟩⟩

/-- `thm:closure` Closure preserves all completions. -/
theorem closure_models (h : Possible U F) :
    Extends U (closure U F) x ↔ Extends U F x := by
  refine ⟨fun hx => ⟨hx.1, (closure_contains h).trans hx.2⟩, ?_⟩
  intro hx
  exact ⟨hx.1, fun _ hq => (mem_closure h).mp hq x hx⟩

/-- `thm:closure` Closure is idempotent. -/
theorem closure_idempotent (h : Possible U F) :
    closure U (closure U F) = closure U F := by
  have h' : Possible U (closure U F) := by
    obtain ⟨x,hx⟩ := h
    exact ⟨x, (closure_models ⟨x,hx⟩).mpr hx⟩
  ext q
  rw [mem_closure h', mem_closure h]
  simp only [Forced, closure_models h]

variable [Fintype α]

/-- `thm:closure` Incompatibility returns failure. -/
theorem infer_none (hF : Valid U F) (ht : Covers U t) :
    inferAll U t F = none ↔ ¬ Possible U F := by
  simp [inferAll, ← run_spec hF ht]

/-- `thm:closure` Compatible input returns the intersection of completions. -/
theorem infer_some (hF : Valid U F) (ht : Covers U t) (h : Possible U F) :
    inferAll U t F = some (closure U F) := by
  rw [inferAll, ite_eq_left ((run_spec hF ht).mpr h)]
  congr 1
  ext q
  simp only [closure, mem_filter, mandatory_spec hF ht]

end AnchoredCycle.Window
