module

public import OrdinalLCA.Lower
public import OrdinalLCA.Labels

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

theorem binary_lower {n h g : ℕ} (width : Fin h → ℕ) (positive : ∀ i, 0 < width i)
    (E : Edges n) (top : Topological E) (degree : ∀ v, indegree E v ≤ 2)
    (label : Leaf width g ↪ Fin n)
    (u : (i : Fin h) → Fin (width i) → Fin n) (hs : specified E label u) :
    reticulationBound width ≤ (hybrids E).card ∧
    (TreeChild E → guardBound width ≤ g) := by
  constructor
  · have he (w : ℕ) : mergerQuota 2 w = w-1 := by
      simp [mergerQuota]
    simpa [reticulationBound, he] using
      (ordinal_lower width positive E top label u hs).2 2 (by decide) degree
  · intro ht
    simpa [guardBound, guardQuota] using
      capped_guards width E top ht label u hs 2 (by decide) degree

theorem normal_sharp {h g : ℕ} (width : Fin h → ℕ)
    (nonempty : 0 < h) (positive : ∀ i, 0 < width i) (hg : guardBound width ≤ g) :
    ∃ (n : ℕ) (root : Fin n) (E : Edges n)
      (label : Leaf width g ↪ Fin n) (u : (i : Fin h) → Fin (width i) → Fin n),
      BinaryNormal E root ∧ specified E label u ∧ (hybrids E).card = reticulationBound width := by
  let s := g - guardBound width
  obtain ⟨label, u, hs⟩ := Cell.labeled nonempty positive s (Nat.add_sub_of_le hg)
  exact ⟨_, _, _, label, u, Cell.normal (Cell.extend_pos positive) (show 0 < h+s by omega),
    hs, Cell.retic_count positive s⟩

theorem native_normal_iff_guards {h g : ℕ} (width : Fin h → ℕ)
    (nonempty : 0 < h) (positive : ∀ i, 0 < width i) :
    NativeNormal width g ↔ guardBound width ≤ g := by
  refine ⟨necessary, fun hg => ?_⟩
  obtain ⟨n, root, E, label, u, he, hs, _⟩ := normal_sharp width nonempty positive hg
  exact ⟨n, root, E, label, u, he, hs⟩

end OrdinalLCA
