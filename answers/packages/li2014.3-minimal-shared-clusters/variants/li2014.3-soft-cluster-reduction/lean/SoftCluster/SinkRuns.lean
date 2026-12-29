module

public import SoftCluster.SinkRunDefs
public import SoftCluster.Sinks
public import SoftCluster.Runs

@[expose] public section

namespace SoftCluster

universe u
variable {α β : Type u} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]

theorem sink_run_greedy {F : Finset (Finset α)} {f : α → β} {k : ℕ}
    (hf : Partition F f) (run : SinkRun F f k) : GreedyRun (relabel f F) k := by
  induction run with
  | stop f h => exact .stop _ h
  | step f p hp _ ih =>
    have hm := sink_minimal hf hp
    have step := partition_step hf hm.1 (Finset.card_pos.mp (by have := hm.2.1; omega))
    exact .step _ _ hm (by rw [← step.2]; exact ih step.1)

theorem greedy_run_sink (F : Finset (Finset α)) {G : Finset (Finset β)} {k : ℕ}
    (run : GreedyRun G k) (f : α → β) (hf : Partition F f) (he : relabel f F = G) :
    SinkRun F f k := by
  induction run with
  | stop G h => exact .stop _ h
  | step G A ha _ ih =>
    subst G
    obtain ⟨p,hp,rfl⟩ := (sinks_exact hf A).mp ha
    have step := partition_step hf ha.1 (Finset.card_pos.mp (by have := ha.2.1; omega))
    exact .step _ p hp (ih _ step.1 step.2)

theorem sink_run_iff (F : Finset (Finset α)) (k : ℕ) :
    SinkRun F id k ↔ GreedyRun F k := by
  obtain ⟨hid,he⟩ := partition_id F
  exact ⟨fun run => by simpa only [he] using sink_run_greedy hid run,
    fun run => greedy_run_sink F run _ hid he⟩

theorem sink_optimal [Nonempty α] (F : Finset (Finset α)) :
    (∃ k, SinkRun F id k) ∧
      ∀ g, SinkRun F id g → ∀ k d, LegalRun F k d → k + d ≤ g ∧ (k = g ↔ d = 0) := by
  obtain ⟨k,hk⟩ := greedy_run_exists F
  exact ⟨⟨k, (sink_run_iff F k).mpr hk⟩,
    fun g hg _ _ h => legal_run_deficit h ((sink_run_iff F g).mp hg)⟩

end SoftCluster
