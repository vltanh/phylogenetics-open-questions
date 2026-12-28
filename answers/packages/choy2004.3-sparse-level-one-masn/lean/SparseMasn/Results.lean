module

public import SparseMasn.Agreement

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}


theorem strict_convention (N : Network n v) (valid : N.Valid) (level : N.LevelOne) :
    N.BlockLevelOne := by
  exact Network.strict_blocks valid level

theorem gall_structure (N : Network n v) (valid : N.Valid) (level : N.BlockLevelOne) :
    v ≤ 4 * n ∧
    (∀ x k, #(N.layer x k) ≤ 2) ∧
    (∀ h, N.Hybrid h → ∃ l m, N.Gall (N.owner h) h l m) ∧
    (∀ s h l m, N.Gall s h l m → s = N.owner h ∧
      N.rank h = N.rank s + l.length + m.length + 1 ∧
      (∀ x, N.ArmTarget x h ↔ x ∈ l ∨ x ∈ m)) ∧
    (∀ x h g, N.ArmTarget x h → N.ArmTarget x g → h = g) ∧
    (∀ s h l m t g r q x, N.Gall s h l m → N.Gall t g r q →
      Network.On s l m x → Network.On t r q x → h = g) := by
  refine ⟨Network.size_bound valid level, Network.layer_bound valid level,
    fun _ => Network.owner_gall valid,?_,fun _ _ _ => Network.ArmTarget.unique valid level,
    fun _ _ _ _ _ _ _ _ _ => Network.Gall.unique valid level⟩
  intro s h l m p
  obtain ⟨_,_,t⟩ := Network.owner_gall valid (p.hybrid valid)
  exact ⟨p.same_split valid level t,p.rank_eq valid level,fun _ => p.arms_eq valid level⟩

theorem grammar_code (N : Network n v) (valid : N.Valid) (level : N.BlockLevelOne) :
    N.states.Represents N ∧
    (∀ u, (N.states.descend u).Nodup ∧ (N.states.descend u).length ≤ 4) ∧
    (∀ u, (N.states.join u).length ≤ 16) ∧
    (∀ u, #(univ.filter (fun a : State v => u ∈ N.states.descend a)) ≤ 4) ∧
    (∀ u i, N.states.Edge u i ↔ N.Live u ∧ N.Live i ∧ N.Edge u.1 i.1 ∧
      (u.2 = true → ∀ h, N.ArmTarget u.1 h →
        i.1 ≠ h ∧ (N.ArmTarget i.1 h → i.2 = true))) ∧
    (∀ u i j, (i,j) ∈ N.states.join u ↔ N.states.Edge u i ∧ N.states.Edge u j ∧
      i.1 ≠ j.1 ∧ (N.Split u.1 → i.2 = true ∨ j.2 = true)) := by
  have r := Network.represents valid level
  exact ⟨r,Network.moves_bounded valid, Network.joins_bounded valid,
    reverse_bound valid r,fun _ _ => Network.move_local valid level,
    fun _ _ _ => Network.join_local valid level⟩

theorem seed_bound (N : Network n v) (valid : N.Valid) (level : N.BlockLevelOne)
    (b : ℕ) (hb : 0 < b) :
    (∑ y, #(N.residue_set b y)) ≤ 4 * v ∧
    (∃ r < b, b * #(N.seeds b r) ≤ 4 * v) ∧
    (∀ r < b, ∀ B, N.seeds b r ⊆ B → ∀ y, #(N.nearby B y) ≤ 2 * b) := by
  exact ⟨Network.total_residues valid level b,Network.sparse_seeds valid level b hb,
    fun _ p _ t => Network.nearby_bound valid level t p⟩

theorem separator (N : Network n v) (valid : N.Valid) (level : N.BlockLevelOne) (b : ℕ)
    (hb : 0 < b) (S : Finset (Fin v)) :
    S ⊆ N.marks S ∧ #(N.marks S) ≤ 4 * #S ∧
    (∀ x y z, N.First (N.marks S) x y → N.First (N.marks S) x z → y = z) ∧
    ∃ B, N.Partition b B := by
  exact ⟨Network.seed_subset,Network.marks_cost valid level S,
    fun _ _ _ => Network.first_unique valid level,Network.partition_exists valid level b hb⟩

theorem state_bounds (N : Network n v) (valid : N.Valid) (level : N.BlockLevelOne) (b : ℕ)
    (B : Finset (Fin v)) (p : N.Partition b B) :
    Linear N.states B ∧ (∀ u, #(boundary N.states B u) ≤ 2) ∧
      ∀ i, #(localRows N.states B i) ≤ 4 * b := by
  exact ⟨partition_linear valid level p,boundary_limit p,local_limit valid p⟩

end SparseMasn
