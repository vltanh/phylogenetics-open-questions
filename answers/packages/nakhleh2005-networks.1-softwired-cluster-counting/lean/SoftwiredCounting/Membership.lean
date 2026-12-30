module

public import SoftwiredCounting.Defs

@[expose] public section

namespace SoftwiredCounting

@[simp] theorem mem_cluster {n m : ℕ} (G : EdgeData n m) a q v l :
    l ∈ cluster G a q v ↔ Desc G a q v l := by
  classical
  simp [cluster]

@[simp] theorem mem_encode {n m : ℕ} (G : EdgeData n m) c l :
    l ∈ encode G c ↔ Encoded G c l := by
  classical
  simp [encode]

@[simp] theorem mem_properClusters {n m : ℕ} (G : EdgeData n m) C :
    C ∈ properClusters G ↔ IsProperCluster G C := by
  classical
  simp [properClusters]

@[simp] theorem mem_cut {n m : ℕ} (G : EdgeData n m) a e :
    e ∈ cut G a ↔ a (G.left e) ≠ a (G.right e) := by simp [cut]

@[simp] theorem mem_incident {n m : ℕ} (G : EdgeData n m) i e :
    e ∈ incident G i ↔ G.left e = i ∨ G.right e = i := by simp [incident]

theorem selected_incident {n m : ℕ} (G : EdgeData n m) q e :
    e ∈ incident G (selected G q e) := by
  unfold selected
  cases q e <;> simp

end SoftwiredCounting
