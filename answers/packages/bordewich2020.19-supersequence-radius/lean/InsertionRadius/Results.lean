module
public import InsertionRadius.Strings
public import InsertionRadius.Sync
public section

namespace InsertionRadius

theorem empty_feasible (cap : Nat) : feasible [] cap := by
  exact ⟨[], Nat.zero_le _, by simp [covers]⟩

end InsertionRadius
