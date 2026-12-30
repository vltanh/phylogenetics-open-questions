module

public import SprtaAugmentation.Display
public import SprtaAugmentation.BlocksDefs

@[expose] public section

namespace SprtaAugmentation

variable (on : ℕ → Bool)

theorem blocks_compatible (n : ℕ) : (blocks n).compatible on false := by
  induction n with
  | zero => simp [blocks, Tree.compatible, localOK]
  | succ n ih => cases h : on n <;> simp [blocks, block, Tree.compatible, localOK, h, ih]

theorem blocks_load (n i : ℕ) (hi : i < n) :
    fetch ((blocks n).parcels on) i =
      if on i then .leaf (6*i+1) else .empty := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp [blocks, block, Tree.parcels, send, fetch]
    split
    · rename_i he
      rw [he]
    · exact ih (by omega)

theorem blocks_display (n : ℕ) :
    (blocks n).display on = variations on n := by
  rw [compatible_display on _ (blocks_compatible on n)]
  suffices ∀ loads : ℕ → View ℕ, (∀ i < n, loads i =
      if on i then .leaf (6*i+1) else .empty) →
      (blocks n).regraft on loads = variations on n from
    this _ (blocks_load on n)
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro loads h
    have sub := ih loads (fun i hi => h i (by omega))
    cases b : on n <;>
      simp [blocks, block, Tree.regraft, splits, sub, h n (by omega), b, variations, variant]
    all_goals cases n <;> rfl

/-- `cor:blocks` Independent choices on triples have distinct topologies. -/
theorem independent_moves (n : ℕ) (other : ℕ → Bool) :
    (blocks n).display on = (blocks n).display other ↔ ∀ i < n, on i = other i := by
  rw [blocks_display, blocks_display]
  induction n with
  | zero => simp [variations]
  | succ n ih =>
    have iff : variant n (on n) = variant n (other n) ↔ on n = other n := by
      cases on n <;> cases other n <;> simp [variant]
    simp only [variations, View.pair.injEq, ih, iff]
    exact ⟨fun h i hi => if eq : i = n then eq.symm ▸ h.1 else h.2 i (by omega),
      fun h => ⟨h _ (by omega), fun i hi => h i (by omega)⟩⟩

end SprtaAugmentation
