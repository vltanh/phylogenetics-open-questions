module

public import TripletMax.FullDefs
public import TripletMax.Cuts

@[expose] public section

namespace TripletMax

open Finset
variable {t g : Tree} {A B X V : Clade} {e : ℕ × ℕ} {z : ℕ}

theorem root_address (t : Tree) (ht : WellFormed t) : lca t (leaves t) = [] := by
  cases t with
  | leaf => rfl
  | fork l r =>
    have d := ht.2.2
    have a := (fresh_union d (leaves_live r)).2
    have b := (fresh_union d.symm (leaves_live l)).2
    rw [union_comm] at b
    simp [lca,leaves,a,b]

theorem root_mono (ht : WellFormed t) (a : A.Nonempty) (h : A ⊆ B)
    (root : lca t A = []) : lca t B = [] := by
  obtain ⟨s,b⟩ := lca_prefix ht a h
  rw [root] at b
  exact (List.append_eq_nil_iff.mp b).1

theorem coalescence_sum (t g : Tree) (ht : WellFormed t) (hg : WellFormed g) :
    coalescence t g + price (depth t) g + depth t (leaves g) =
    ∑ x ∈ leaves g, depth t {x} := by
  induction g with
  | leaf => simp [coalescence,price,leaves]
  | fork l r il ir =>
    obtain ⟨hl,hr,d⟩ := hg
    rw [coalescence,price,leaves,sum_union d,← il hl,← ir hr,span]
    have a : depth t (leaves l ∪ leaves r) ≤ depth t (leaves l) :=
      (lca_prefix ht (leaves_live l) subset_union_left).length_le
    have b : depth t (leaves l ∪ leaves r) ≤ depth t (leaves r) :=
      (lca_prefix ht (leaves_live r) subset_union_right).length_le
    omega

/-- `lem:complete` Telescoping identity for complete single-copy input. -/
theorem complete_coal (ht : On X t) (hg : On X g) :
    coalescence t g + price (depth t) g = depthSum t := by
  have h := coalescence_sum t g ht.1 hg.1
  rw [hg.2,← ht.2,depth,root_address t ht.1,List.length_nil,add_zero] at h
  exact h

theorem spine_labels (g : Tree) (L : List ℕ) :
    leaves (spine g L) = leaves g ∪ L.toFinset := by
  induction L with
  | nil => simp [spine]
  | cons x xs ih => simp [spine,leaves,ih,union_assoc]

theorem spine_ok (g : Tree) (hg : WellFormed g) (L : List ℕ)
    (d : Disjoint (leaves g) L.toFinset) (h : L.Nodup) : WellFormed (spine g L) := by
  induction L with
  | nil => exact hg
  | cons x xs ih =>
    obtain ⟨nx,hx⟩ := List.nodup_cons.mp h
    have dx : Disjoint (leaves g) xs.toFinset := by
      exact d.mono_right (by simp)
    have gx : x ∉ leaves g := fun y => disjoint_left.mp d y (by simp)
    rw [spine,WellFormed]
    exact ⟨ih dx hx,trivial,by simp [spine_labels,leaves,gx,nx]⟩

theorem fill_on (hg : WellFormed g) (h : leaves g ⊆ X) : On X (fill X g) := by
  refine ⟨spine_ok _ hg _ (by rw [sort_toFinset]; exact disjoint_sdiff) (sort_nodup _ _),?_⟩
  rw [fill,spine_labels,sort_toFinset,union_comm,sdiff_union_of_subset h]

theorem spine_price (w : Price) (g : Tree) (L : List ℕ) :
    price w g ≤ price w (spine g L) := by
  induction L with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [spine,price]; omega

theorem spine_root (ht : WellFormed t) (g : Tree) (root : lca t (leaves g) = [])
    (L : List ℕ) :
    price (depth t) (spine g L) = price (depth t) g ∧
    duplications t (spine g L) = duplications t g + L.length := by
  induction L with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    have u : lca t (leaves (spine g xs)) = [] := root_mono ht (leaves_live _)
      (by rw [spine_labels]; exact subset_union_left) root
    have k := root_mono ht (leaves_live (spine g xs))
      (B := leaves (spine g xs) ∪ leaves (.leaf x)) subset_union_left u
    simp [spine,price,duplications,ih.1,ih.2,depth,nodeDup,k,u,Nat.add_assoc]

theorem spine_dup (ht : WellFormed t) (g : Tree) (L : List ℕ)
    (hg : WellFormed (spine g L)) (sub : leaves (spine g L) ⊆ leaves t) :
    duplications t (spine g L) ≤ duplications t g + L.length ∧
    (duplications t (spine g L) = duplications t g + L.length →
     lca t (leaves (spine g L)) = lca t (leaves g)) := by
  induction L with
  | nil => exact ⟨le_rfl,fun _ => rfl⟩
  | cons x xs ih =>
    rw [spine] at hg sub ⊢
    obtain ⟨hl,_,d⟩ := hg
    obtain ⟨bound,force⟩ := ih hl (subset_union_left.trans sub)
    have neq : lca t (leaves (spine g xs) ∪ leaves (.leaf x)) ≠
        lca t (leaves (.leaf x)) := by
      obtain ⟨y,hy⟩ := leaves_live (spine g xs)
      have nx : x ≠ y := fun e => disjoint_left.mp d hy (e ▸ mem_singleton_self x)
      exact lca_nontrivial_ne_leaf t ht _ x y (mem_union_right _ (mem_singleton_self x))
        (mem_union_left _ hy) nx sub
    simp only [duplications,nodeDup,List.length_cons,or_iff_left neq]
    split
    · rename_i k
      exact ⟨by omega,fun h => k.trans (force (by omega))⟩
    · exact ⟨by omega,fun _ => by omega⟩

theorem fill_root (ht : On X t) (g : Tree) (root : lca t (leaves g) = [])
    (sub : leaves g ⊆ X) :
    price (depth t) (fill X g) = price (depth t) g ∧
    duplications t (fill X g) = duplications t g + (X.card - (leaves g).card) := by
  unfold fill
  have h := spine_root ht.1 _ root ((X \ leaves g).sort (· ≤ ·))
  rwa [length_sort,card_sdiff_of_subset sub] at h

theorem fill_dup (ht : On X t) (hg : WellFormed g) (sub : leaves g ⊆ X) :
    duplications t (fill X g) ≤ duplications t g + (X.card - (leaves g).card) ∧
    (duplications t (fill X g) = duplications t g + (X.card - (leaves g).card) →
      lca t (leaves g) = []) := by
  have a := fill_on hg sub
  have h := spine_dup ht.1 g ((X \ leaves g).sort (· ≤ ·)) a.1 (a.2.trans ht.2.symm).subset
  rw [length_sort,card_sdiff_of_subset sub] at h
  refine ⟨h.1,fun eq => ?_⟩
  rw [← h.2 eq]
  exact (congrArg (lca t) (a.2.trans ht.2.symm)).trans (root_address t ht.1)

theorem fill_coal (ht : On X t) (hg : WellFormed g) (sub : leaves g ⊆ X) :
    coalescence t (fill X g) + price (depth t) g ≤ depthSum t := by
  rw [← complete_coal ht (fill_on hg sub)]
  exact Nat.add_le_add_left (spine_price _ _ _) _

end TripletMax
