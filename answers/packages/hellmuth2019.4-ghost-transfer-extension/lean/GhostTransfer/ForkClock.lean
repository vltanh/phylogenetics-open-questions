module

public import GhostTransfer.ForkData
public import GhostTransfer.Trace
public import GhostTransfer.Timing

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

namespace Forks

omit [DecidableEq S] in
theorem guide_spec (u : V) : Support I u (guide I u) := by
  rw [guide,dite_eq_left (support_nonempty I u)]
  exact Classical.choose_spec _

omit [Fintype S] [DecidableEq S] in
@[simp] theorem attach_ne_plant (v : V) : attach I v ≠ .plant := by unfold attach; split <;> simp
omit [Fintype S] [DecidableEq S] in
@[simp] theorem attach_ne_upper (v : V) (s : S) : attach I v ≠ .upper s := by unfold attach; split <;> simp
omit [Fintype S] [DecidableEq S] in
@[simp] theorem attach_ne_lower (v : V) (s : S) : attach I v ≠ .lower s := by unfold attach; split <;> simp
omit [Fintype S] [DecidableEq S] in
@[simp] theorem attach_ne_tip (v : V) (s : S) : attach I v ≠ .tip s := by unfold attach; split <;> simp

omit [Fintype S] [DecidableEq S] in
theorem attach_gene {u v : V} : attach I v = .gene u ↔ VEdge I u v := by
  unfold attach
  split
  · rename_i h
    exact ⟨by simp,fun e => (top_incoming I e h).elim⟩
  · rename_i h
    have hr : v ≠ I.root := fun e => h (.inl e)
    have hc : I.crossed v = false := by
      cases e : I.crossed v
      · rfl
      · exact (h (.inr e)).elim
    simp [VEdge,hr,hc]

omit [Fintype S] [DecidableEq S] in
theorem attach_top {v : V} (h : Top I v) : attach I v = .crown := by simp [attach,h]

omit [DecidableEq S] in
theorem gene_day (v : V) :
    2 * (I.depth v : ℚ) + 2 ≤ (net I).day (.gene v) ∧
    (net I).day (.gene v) ≤ 2 * (I.depth v : ℚ) + 5/2 := by
  simp only [net]
  split <;> constructor <;> linarith

omit [DecidableEq S] in
theorem early (v : V) : (net I).day (attach I v) < 2 * (I.depth v : ℚ) + 2 := by
  unfold attach
  split
  · simp only [net]; positivity
  · rename_i hn
    have hr : v ≠ I.root := fun e => hn (.inl e)
    have hd : (I.depth (I.parent v) : ℚ) + 1 ≤ I.depth v := by
      exact_mod_cast Nat.succ_le_of_lt (I.parent_depth v hr)
    linarith [(gene_day I (I.parent v)).2]

omit [DecidableEq S] in
theorem last (v : V) : (net I).day (.gene v) < 2 * (maxDepth I : ℚ) + 3 := by
  have h : (I.depth v : ℚ) ≤ maxDepth I := by exact_mod_cast depth_le_max I v
  linarith [(gene_day I v).2]

omit [DecidableEq S] in
theorem rising (x y : Socket V S) (e : (net I).edge x y) :
    (net I).day x < (net I).day y := by
  change link I x y at e
  cases y with
  | plant => exact e.elim
  | crown =>
    cases (show x = .plant from e)
    norm_num [net]
  | gene v =>
    rw [show x = attach I v from e]
    exact (early I v).trans_le (gene_day I v).1
  | upper s =>
    rcases e with rfl|⟨u,rfl,_⟩
    · simp only [net]; positivity
    · exact last I u
  | lower s =>
    rcases e with rfl|⟨u,rfl,_⟩
    · simp only [net]; linarith
    · exact (last I u).trans (by simp only [net];linarith)
  | tip s =>
    rw [show x = .lower s from e]
    simp only [net]
    linarith

omit [DecidableEq S] in
theorem event_day {v : V} (l : I.event v ≠ .leaf) (s : I.event v ≠ .speciation) :
    (net I).arcDay (arrival I v) (geneTime I v) := by
  rw [geneTime,ite_eq_right l]
  exact ⟨rfl,early I v,by norm_num [arrival,net,s]⟩

omit [DecidableEq S] in
theorem landing_day {v : V} (h : I.crossed v = true) :
    (net I).arcDay (arrival I v) (geneTime I (I.parent v)) := by
  have l := parent_internal I (transferred_ne_root I h)
  have hd : (I.depth (I.parent v) : ℚ) < I.depth v := by
    exact_mod_cast I.parent_depth v (transferred_ne_root I h)
  rw [geneTime,ite_eq_right l]
  refine ⟨rfl,?_,?_⟩
  · change (net I).day (attach I v) < _
    rw [attach_top I (.inr h)]
    simp only [net]
    positivity
  · change _ < (net I).day (.gene v)
    linarith [(gene_day I v).1]

omit [DecidableEq S] in
theorem synchronous {v : V} {x : Socket V S} (e : image I v = .inl x) :
    geneTime I v = (net I).day x := by
  unfold image at e
  split at e
  · rename_i l
    cases e
    simp [geneTime,l,net]
  split at e
  · rename_i s
    cases e
    simp [geneTime,s,net]
  · contradiction

end Forks

end
end GhostTransfer
