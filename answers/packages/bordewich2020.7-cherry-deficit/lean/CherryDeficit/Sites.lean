module
public import CherryDeficit.Normalize
@[expose] public noncomputable section
namespace CherryDeficit
open Finset

def sites (X : Finset ℕ) (D : Diagram) : Finset Edge :=
  X.biUnion fun u => (range (D.slots u).length).image fun i => (u,i)

def child (D : Diagram) (p : Edge) := (D.slots p.1).getD p.2 0

def offset (X : Finset ℕ) := X.sup id + 1
def ret (X : Finset ℕ) (u : ℕ) := offset X + Nat.pair u 0
def branch (X : Finset ℕ) (p : Edge) := offset X + Nat.pair p.1 (p.2+1)
def point (X : Finset ℕ) (D : Diagram) (u i : ℕ) :=
  if i < (D.slots u).length then branch X (u,i) else u

variable {X : Finset ℕ} {D : Diagram} {u i v root : ℕ} {p : Edge}

@[simp] theorem site_mem : p ∈ sites X D ↔ p.1 ∈ X ∧ p.2 < (D.slots p.1).length := by
  rcases p with ⟨u,i⟩;simp [sites]

theorem child_spec (m : p ∈ sites X D) : (D.slots p.1)[p.2]? = some (child D p) := by
  have h := (site_mem.mp m).2
  rw [List.getElem?_eq_getElem h,child,List.getD_eq_getElem _ _ h]

theorem target_mem (h : Valid X D) (m : p ∈ sites X D) : child D p ∈ X ∧
    D.order.idxOf p.1 < D.order.idxOf (child D p) :=
  h.2.2.1 _ (site_mem.mp m).1 _ (List.mem_of_getElem? (child_spec m))

theorem target_other (h : Valid X D) (hd : D.order.head? = some root)
    (m : p ∈ sites X D) : child D p ≠ root := by
  intro e
  have := (target_mem h m).2
  rw [e,head_rank hd] at this;omega

theorem count_range (l : List ℕ) (v : ℕ) :
    (∑ i ∈ range l.length, if l.getD i 0 = v then 1 else 0) = l.count v := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons,sum_range_succ']
    simp only [List.getD_eq_getElem?_getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
      Option.getD_some,List.count_cons,beq_iff_eq]
    simpa only [List.getD_eq_getElem?_getD] using congrArg (fun k => k + if a = v then 1 else 0) ih

theorem site_count (X : Finset ℕ) (D : Diagram) (v : ℕ) :
    ((sites X D).filter fun p => child D p = v).card = load X D.slots v := by
  unfold sites load
  rw [card_filter,sum_biUnion]
  · apply sum_congr rfl
    intro u _
    rw [sum_image (by intro i _ j _ e;exact (Prod.mk.inj e).2)]
    exact count_range (D.slots u) v
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro p a b
  obtain ⟨_,_,rfl⟩ := mem_image.mp a
  obtain ⟨_,_,e⟩ := mem_image.mp b
  exact ne (Prod.mk.inj e).1.symm

theorem root_has (hn : 2 ≤ X.card) (h : Valid X D) (hd : D.order.head? = some root) :
    0 < (D.slots root).length := by
  obtain ⟨s,ord⟩ := List.head?_eq_some_iff.mp hd
  cases s with
  | nil =>
    have e := h.2.1
    rw [ord] at e
    simp at e
    subst X; simp at hn
  | cons v l =>
    have q : v ∈ X := (valid_mem h).mp (by simp [ord])
    have ne : root ≠ v := by
      have m := h.1;rw [ord,List.nodup_cons] at m
      exact fun e => m.1 (by simp [e])
    have c : 0 < ((sites X D).filter fun p => child D p = v).card := by
      rw [site_count,load,h.2.2.2 _ q,hd];simp [ne]
    obtain ⟨p,hp⟩ := card_pos.mp c
    obtain ⟨k,e⟩ := mem_filter.mp hp
    have lt := (target_mem h k).2
    rw [e,ord] at lt
    have t : root = p.1 := by
      by_contra a
      simp [ne,a] at lt
    rw [t]
    exact Nat.zero_lt_of_lt (site_mem.mp k).2

theorem below (m : u ∈ X) : u < offset X := Nat.lt_succ_of_le (le_sup (f:=id) m)
@[simp] theorem ret_eq : ret X u = ret X v ↔ u = v := by simp [ret,Nat.pair_eq_pair]
@[simp] theorem br_eq {q} : branch X p = branch X q ↔ p = q := by
  simp [branch,Nat.pair_eq_pair,Prod.ext_iff]
@[simp] theorem rb : ret X u ≠ branch X p := by simp [ret,branch,Nat.pair_eq_pair]
@[simp] theorem br : branch X p ≠ ret X u := Ne.symm rb
theorem ret_ne (m : u ∈ X) (v) : ret X v ≠ u := by have := below m;unfold ret;omega
theorem branch_ne (m : u ∈ X) (p) : branch X p ≠ u := by have := below m;unfold branch;omega

theorem point_ret (m : u ∈ X) (i v) : point X D u i ≠ ret X v := by
  unfold point;split
  · exact br
  exact Ne.symm (ret_ne m _)

theorem point_eq {j} (m : u ∈ X) (n : v ∈ X) (a : i ≤ (D.slots u).length)
    (b : j ≤ (D.slots v).length) : point X D u i = point X D v j ↔ u = v ∧ i = j := by
  unfold point
  split_ifs with s t
  · simp
  · simp [branch_ne n]; grind
  · simp [Ne.symm (branch_ne m _)];grind
  grind

end CherryDeficit
