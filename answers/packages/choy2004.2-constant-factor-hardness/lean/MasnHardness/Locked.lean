module

public import MasnHardness.Live

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

namespace LiteralCase
open Arm

variable {q : ℕ} {W : Switch q} {i j k : Slot q} {r s : Layer q}
  {x y z : Arm q} {A B H : Finset (Slot q)} {S : Finset (Arm q)}
  {K : Finset (Option (Slot q))}

def Locked (i : Slot q) : Arm q → Prop
  | .first j | .step j _ | .join j _ | .tip j | .start j | .rung j _ _ | .last j => j = i
  | _ => False

def locked (i : Slot q) := verticesOf (Locked i)

lemma locked_iff : x ∈ locked i ↔ Locked i x := by simp [locked,verticesOf]

lemma locked_live (hi : some i ∈ K) (hj : some j ∈ K) (g : Linked W i j) :
    locked i ⊆ live (tower W) K := by
  intro x hx
  have l := locked_iff.mp hx
  cases x with
  | tip =>
    obtain rfl := (show _ = i from l).symm
    exact selected (mark_tip _) hi
  | first =>
    obtain rfl := (show _ = i from l).symm
    exact live_parent (edge_reach (tower_edge.mpr
      (show join i 0 ∈ routed W (first i) from by simp [routed]))) (join_live hj g _)
  | step _ r =>
    obtain rfl := (show _ = i from l).symm
    exact live_parent (edge_reach (tower_edge.mpr
      (show join i r ∈ routed W (step i r) from by simp [routed]))) (join_live hj g _)
  | join =>
    obtain rfl := (show _ = i from l).symm
    exact join_live hj g _
  | start =>
    obtain rfl := (show _ = i from l).symm
    exact start_live hi
  | rung =>
    obtain rfl := (show _ = i from l).symm
    exact rung_live hi _ _
  | last =>
    obtain rfl := (show _ = i from l).symm
    exact last_live hi
  | _ => contradiction

lemma lock_out (y z : Arm q) (a : y ∈ routed W x) (b : z ∈ routed W x)
    (hy : Locked i y) (hz : Locked i z) (n : y ≠ z) : safe (tower W) (locked i) x :=
  Or.inr (Or.inl ⟨y,locked_iff.mpr hy,z,locked_iff.mpr hz,tower_edge.mpr a,tower_edge.mpr b,n⟩)

lemma lock_in (y z : Arm q) (a : y ∈ goesIn W x) (b : z ∈ goesIn W x)
    (hy : Locked i y) (hz : Locked i z) (n : y ≠ z) : safe (tower W) (locked i) x :=
  Or.inr (Or.inr ⟨y,locked_iff.mpr hy,z,locked_iff.mpr hz,tower_from.mpr a,tower_from.mpr b,n⟩)

lemma secured (W : Switch q) (i : Slot q) (x : Arm q) (hx : x ∈ locked i) :
    safe (tower W) (locked i) x := by
  have l := locked_iff.mp hx
  cases x with
  | tip => exact Or.inl ⟨_,rfl⟩
  | first =>
    obtain rfl := (show _ = i from l).symm
    exact lock_out (step i 0) (join i 0) (by simp [routed]) (by simp [routed]) rfl rfl (by simp)
  | step _ r =>
    obtain rfl := (show _ = i from l).symm
    refine lock_out (nextStep i r) (join i r) (by simp [routed]) (by simp [routed]) ?_ rfl ?_
    · unfold nextStep;split <;> rfl
    · unfold nextStep;split <;> simp
  | join _ r =>
    obtain rfl := (show _ = i from l).symm
    refine lock_in (step i r) (if r = 0 then first i else join i (retreat r))
      (by simp [goesIn]) (by simp [goesIn]) rfl ?_ ?_
    · split <;> rfl
    · split <;> simp
  | start =>
    obtain rfl := (show _ = i from l).symm
    exact lock_out (rung i 0 false) (rung i 0 true) (by simp [routed]) (by simp [routed])
      rfl rfl (by simp)
  | rung _ r b =>
    obtain rfl := (show _ = i from l).symm
    by_cases m : r = 0
    · subst r
      exact lock_out (rung i (advance 0) false) (rung i (advance 0) true)
        (by simp [routed,nextRung,depth]) (by simp [routed,nextRung,depth]) rfl rfl (by simp)
    exact lock_in (rung i (retreat r) false) (rung i (retreat r) true)
      (by simp [goesIn,m]) (by simp [goesIn,m]) rfl rfl (by simp)
  | last =>
    obtain rfl := (show _ = i from l).symm
    exact lock_in (rung i (Fin.last _) false) (rung i (Fin.last _) true)
      (by simp [goesIn]) (by simp [goesIn]) rfl rfl (by simp)
  | _ => contradiction

def level : Arm q → ℕ
  | .step _ r | .rung _ r _ => r.val+1
  | .last _ => depth q+1
  | .tip _ => depth q+2
  | _ => 0

def distance (i : Slot q) (x : Arm q) := if Locked i x then level x else 0

lemma distance_step (i : Slot q) (e : Edge (tower W) x y) :
    distance i y ≤ distance i x + 1 := by
  have m := tower_from.mp e
  cases y with
  | step j r =>
    rw [goesIn,mem_singleton] at m
    subst x
    by_cases h : r = 0
    · subst r
      by_cases n : j = i <;> simp [distance,Locked,level,n]
    by_cases g : j = i <;> simp [distance,h,Locked,g,level,retreat]; omega
  | rung j r b =>
    rw [goesIn] at m
    split at m
    next h =>
      subst r
      obtain rfl := mem_singleton.mp m
      by_cases n : j = i <;> simp [distance,Locked,level,n]
    next h =>
      rw [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl <;> by_cases g : j = i <;>
        simp [distance,Locked,g,level,retreat] <;> omega
  | last j | tip j =>
    rw [goesIn,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl <;> by_cases g : j = i <;> simp [distance,Locked,g,level]
  | _ => simp [distance,level]

lemma slow (p : Pruned (tower W) K S) (hi : some i ∈ K) (hj : some j ∈ K)
    (g : Linked W i j) (e : Link (tower W) S x y) : distance i y ≤ distance i x + 1 := by
  refine (e.rise (distance i) ?_).1
  intro u v t
  refine ⟨distance_step i t,?_⟩
  intro a
  apply survive p (locked_live hi hj g) (secured W i)
  by_contra m
  have k : ¬Locked i v := fun t => m (locked_iff.mpr t)
  simp [distance,k] at a

lemma exclusive (a : 0 < distance i x) (b : 0 < distance j x) : i = j := by
  have m : ∀ {k}, 0 < distance k x → Locked k x := by
    intro k p
    by_contra h
    simp [distance,h] at p
  have u := m a
  have v := m b
  cases x <;> first | contradiction | exact Eq.trans (Eq.symm u) v

end LiteralCase

end
end MasnHardnessChallenge
