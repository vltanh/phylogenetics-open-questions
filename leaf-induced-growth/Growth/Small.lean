module
public import Growth.Data
import Mathlib.Tactic
@[expose] public section
namespace LeafGrowth
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem small_leaf : profile .leaf ∈ small := by decide +kernel
theorem small_closed : ∀ x ∈ small, ∀ y ∈ small, x.n + y.n ≤ 9 → combine x y ∈ small := by
  have chk : ∀ x ∈ small, ∀ y ∈ small, x.n + y.n ≤ 9 →
      ∃ z ∈ small, z.n = x.n+y.n ∧
        (∀ k ∈ z.d, k ∈ merge x.d y.d) ∧ (∀ k ∈ merge x.d y.d, k ∈ z.d) := by decide +kernel
  intro x hx y hy h
  obtain ⟨⟨n,d⟩,hz,rfl,h₁,h₂⟩ := chk x hx y hy h
  have e : d = merge x.d y.d := Finset.Subset.antisymm (fun _ => h₁ _) (fun _ => h₂ _)
  subst d
  exact hz

theorem small_complete (t : Tree) (ht : leaves t ≤ 9) : profile t ∈ small := by
  induction t with
  | leaf => exact small_leaf
  | node x y hx hy =>
    change leaves x + leaves y ≤ 9 at ht
    exact small_closed _ (hx (by omega)) _ (hy (by omega)) ht
end LeafGrowth
