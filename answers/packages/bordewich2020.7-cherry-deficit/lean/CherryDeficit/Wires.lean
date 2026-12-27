module
public import CherryDeficit.Sites
@[expose] public noncomputable section
namespace CherryDeficit
open Finset

def frame (X : Finset ℕ) (D : Diagram) (r : ℕ) :=
  X ∪ ((X.erase r).image (ret X) ∪ (sites X D).image (branch X))

def connection (X : Finset ℕ) (D : Diagram) (p : Edge) :=
  (branch X p,ret X (child D p))

def wires (X : Finset ℕ) (D : Diagram) (r : ℕ) (S : Finset Edge) :=
  ((X.erase r).image fun u => (ret X u,point X D u 0)) ∪
    ((sites X D).image (fun p => (branch X p,point X D p.1 (p.2+1))) ∪ S.image (connection X D))

def expansion (X : Finset ℕ) (D : Diagram) (r : ℕ) : Network :=
  ⟨frame X D r,wires X D r (sites X D),point X D r 0⟩

variable {X : Finset ℕ} {D : Diagram} {S : Finset Edge} {r x y u i : ℕ} {p : Edge}

theorem wire_mem : (x,y) ∈ wires X D r S ↔
    (∃ u ∈ X.erase r, ret X u = x ∧ point X D u 0 = y) ∨
    (∃ p ∈ sites X D, branch X p = x ∧ point X D p.1 (p.2+1) = y) ∨
    ∃ p ∈ S, branch X p = x ∧ ret X (child D p) = y := by
  simp only [wires,connection,mem_union,mem_image,Prod.mk.injEq]

theorem vertex_mem : x ∈ frame X D r ↔ x ∈ X ∨
    (∃ u ∈ X.erase r, ret X u = x) ∨ ∃ p ∈ sites X D, branch X p = x := by
  simp only [frame,mem_union,mem_image]

theorem point_mem (m : u ∈ X) (r i) : point X D u i ∈ frame X D r := by
  rw [vertex_mem]; unfold point
  split
  next e => exact .inr (.inr ⟨(u,i),site_mem.mpr ⟨m,e⟩,rfl⟩)
  exact .inl m

theorem before_ret (v) :
    before (wires X D r S) (ret X v) = (S.filter fun p => child D p = v).image (branch X) := by
  ext a
  rw [in_before,wire_mem,mem_image]
  constructor
  · rintro (⟨u,h,_,e⟩|⟨p,h,_,e⟩|⟨p,h,b,e⟩)
    · exact (point_ret (mem_erase.mp h).2 _ _ e).elim
    · exact (point_ret (site_mem.mp h).1 _ _ e).elim
    exact ⟨p,mem_filter.mpr ⟨h,ret_eq.mp e⟩,b⟩
  rintro ⟨p,h,e⟩
  obtain ⟨m,f⟩ := mem_filter.mp h
  exact .inr (.inr ⟨p,m,e,ret_eq.mpr f⟩)

theorem before_point (m : u ∈ X) (b : i ≤ (D.slots u).length) :
    before (wires X D r S) (point X D u i) =
      if i = 0 then (if u = r then ∅ else {ret X u}) else {branch X (u,i-1)} := by
  ext a
  rw [in_before,wire_mem]
  constructor
  · rintro (⟨v,h,rfl,e⟩|⟨p,h,rfl,e⟩|⟨p,_,_,e⟩)
    · obtain ⟨rfl,rfl⟩ := (point_eq (mem_erase.mp h).2 m (Nat.zero_le _) b).mp e
      simp [(mem_erase.mp h).1]
    · obtain ⟨h1,h2⟩ := site_mem.mp h
      obtain ⟨eq,eq'⟩ := (point_eq h1 m h2 b).mp e
      rw [←eq,←eq']
      simp
    exact (point_ret m _ _ e.symm).elim
  cases i with
  | zero =>
    by_cases h : u = r
    · simp [h]
    simp only [ite_true,ite_eq_right h,mem_singleton]
    rintro rfl
    exact .inl ⟨u,mem_erase.mpr ⟨h,m⟩,rfl,rfl⟩
  | succ i =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,mem_singleton]
    rintro rfl
    exact .inr (.inl ⟨(u,i),site_mem.mpr ⟨m,b⟩,rfl,rfl⟩)

theorem after_tax (m : u ∈ X) : after (wires X D r S) u = ∅ := by
  ext y
  rw [in_after,wire_mem]
  simp [ret_ne m,branch_ne m]

theorem after_ret (m : u ∈ X.erase r) :
    after (wires X D r S) (ret X u) = {point X D u 0} := by
  ext y
  rw [in_after,wire_mem]
  simp [Ne.symm (mem_erase.mp m).1,(mem_erase.mp m).2,eq_comm]

theorem after_branch (m : p ∈ sites X D) :
    after (wires X D r S) (branch X p) =
      if p ∈ S then {point X D p.1 (p.2+1),ret X (child D p)} else {point X D p.1 (p.2+1)} := by
  ext y
  rw [in_after,wire_mem]
  simp only [rb,br_eq,false_and]
  by_cases e : p ∈ S <;> simp [m,e,eq_comm]

end CherryDeficit
