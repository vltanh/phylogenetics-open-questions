module

public import TripletMax.Fill

@[expose] public section

namespace TripletMax

open Finset
variable {t g : Tree} {A B X V : Clade} {e : ℕ × ℕ} {z : ℕ}

theorem pair_leaves (e : ℕ × ℕ) : leaves (cherryGene e) = {e.1,e.2} := by
  simp [cherryGene,leaves]

theorem pair_on (e : ℕ × ℕ) (h : e.1 ≠ e.2) : WellFormed (cherryGene e) := by
  simp [cherryGene,leaves,WellFormed,h]

theorem wedge_shape (a : Tagged X e z) :
    WellFormed (wedge e z) ∧ leaves (wedge e z) ⊆ X ∧ (leaves (wedge e z)).card = 3 := by
  obtain ⟨u,v,n,h,s,k⟩ := a
  refine ⟨⟨pair_on e n,trivial,by simp [pair_leaves,leaves,Ne.symm s,Ne.symm k]⟩,?_,?_⟩
  · simp [wedge,leaves,pair_leaves,insert_subset_iff,u,v,h]
  · simp [wedge,leaves,pair_leaves,n,s,k]

theorem branch_on (a : Tagged X e z) : On X (branchGene X e z) := by
  obtain ⟨h,b,_⟩ := wedge_shape a
  exact fill_on h b

theorem wedge_dup (a : Tagged X e z) (ht : On X t) :
    duplications t (wedge e z) =
      if lca t {e.1,e.2} = lca t (leaves (wedge e z)) then 1 else 0 := by
  obtain ⟨_,sub,_⟩ := wedge_shape a
  have eq := ht.2.symm.subset
  obtain ⟨u,v,n,_,nz,_⟩ := a
  have d := (cherry_exact ht.1 e (eq u) (eq v) n).1
  have m := lca_nontrivial_ne_leaf t ht.1 (leaves (wedge e z)) z e.1
    (by simp [wedge,leaves]) (by simp [wedge,leaves,pair_leaves])
    (Ne.symm nz) (sub.trans eq)
  change duplications t (cherryGene e) + 0 +
    (if lca t (leaves (wedge e z)) = lca t (leaves (cherryGene e)) ∨
      lca t (leaves (wedge e z)) = lca t {z} then 1 else 0) = _
  simp only [d, zero_add, or_iff_left m,pair_leaves]
  simp only [eq_comm]

/-- `lem:complete` Upper bounds for a completed triple. -/
theorem branch_bound (a : Tagged X e z) (ht : On X t) :
    duplications t (branchGene X e z) ≤ X.card - 3 + topPair t e ∧
    coalescence t (branchGene X e z) + depth t {e.1,e.2} ≤ depthSum t := by
  obtain ⟨hg,sub,n⟩ := wedge_shape a
  obtain ⟨up,force⟩ := fill_dup ht hg sub
  rw [n,wedge_dup a ht] at up force
  constructor
  · unfold branchGene topPair
    split
    · split at up <;> omega
    · rename_i bad
      by_contra no
      split at up
      · rename_i heq
        exact bad (heq.trans (force (by rw [ite_eq_left heq]; omega)))
      · omega
  · have cost := fill_coal ht hg sub
    have le : depth t {e.1,e.2} ≤ price (depth t) (wedge e z) := by
      have eq : price (depth t) (cherryGene e) = depth t {e.1,e.2} := by
        rw [← pair_leaves]
        simp [cherryGene,price,leaves]
      rw [wedge,price,eq]
      omega
    exact (Nat.add_le_add_left le _).trans cost

/-- `lem:complete` Equality for a triple spanning the species root. -/
theorem branch_equal (a : Tagged X e z) (ht : On X t)
    (h : lca t (leaves (wedge e z)) = []) :
    duplications t (branchGene X e z) = X.card - 3 + topPair t e ∧
    coalescence t (branchGene X e z) + depth t {e.1,e.2} = depthSum t := by
  obtain ⟨_,sub,n⟩ := wedge_shape a
  obtain ⟨priceEq,dupEq⟩ := fill_root ht _ h sub
  constructor
  · rw [branchGene,dupEq,n,wedge_dup a ht,h,topPair,Nat.add_comm]
  · have cost := complete_coal ht (branch_on a)
    have base : price (depth t) (wedge e z) = depth t {e.1,e.2} := by
      change 0 + 0 + depth t (leaves (cherryGene e)) + 0 +
        depth t (leaves (wedge e z)) = _
      rw [pair_leaves,show depth t (leaves (wedge e z)) = 0 from by rw [depth,h];rfl]
      simp
    rw [branchGene,priceEq,base] at cost
    exact cost

theorem terminal_on (u v : ℕ) (hu : u ∈ X) (hv : v ∈ X) (ne : u ≠ v) :
    On X (pairGene X u v) := by
  exact fill_on (pair_on (u,v) ne) (by simp [pair_leaves,insert_subset_iff,hu,hv])

/-- `lem:complete` Upper bounds for a completed pair. -/
theorem pair_bound (ht : On X t) (u v : ℕ) (hu : u ∈ X) (hv : v ∈ X) (ne : u ≠ v) :
    duplications t (pairGene X u v) ≤ X.card - 2 ∧
    coalescence t (pairGene X u v) + depth t {u,v} ≤ depthSum t := by
  have a := pair_on (u,v) ne
  have sub : leaves (cherryGene (u,v)) ⊆ X := by simp [pair_leaves,insert_subset_iff,hu,hv]
  have d := (cherry_exact ht.1 (u,v) (ht.2.symm.subset hu) (ht.2.symm.subset hv) ne).1
  have bd := (fill_dup ht a sub).1
  have eq : price (depth t) (cherryGene (u,v)) = depth t {u,v} := by
    rw [show ({u,v} : Clade) = leaves (cherryGene (u,v)) from (pair_leaves (u,v)).symm]
    simp [price,leaves,cherryGene]
  rw [d,pair_leaves] at bd
  exact ⟨by simpa [ne,pairGene] using bd,eq ▸ fill_coal ht a sub⟩

/-- `lem:complete` Equality for a pair spanning the species root. -/
theorem pair_equal (ht : On X t) (u v : ℕ) (hu : u ∈ X) (hv : v ∈ X) (ne : u ≠ v)
    (root : depth t {u,v} = 0) :
    duplications t (pairGene X u v) = X.card - 2 ∧
    coalescence t (pairGene X u v) = depthSum t := by
  have sub : leaves (cherryGene (u,v)) ⊆ X := by simp [pair_leaves,insert_subset_iff,hu,hv]
  have d := (cherry_exact ht.1 (u,v) (ht.2.symm.subset hu) (ht.2.symm.subset hv) ne).1
  have top : lca t (leaves (cherryGene (u,v))) = [] := by
    rw [pair_leaves]
    exact List.length_eq_zero_iff.mp root
  obtain ⟨p,q⟩ := fill_root ht _ top sub
  rw [d,pair_leaves] at q
  have c := complete_coal ht (terminal_on u v hu hv ne)
  have z : price (depth t) (cherryGene (u,v)) = 0 := by
    simp [price,leaves,cherryGene,root]
  rw [pairGene,p,z,add_zero] at c
  exact ⟨by simpa [ne,pairGene] using q,c⟩

end TripletMax
