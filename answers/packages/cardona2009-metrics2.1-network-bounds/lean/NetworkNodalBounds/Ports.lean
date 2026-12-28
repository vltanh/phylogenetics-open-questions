module

public import NetworkNodalBounds.Program
public import NetworkNodalBounds.Graph

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

open Network
namespace Plan
variable {n : ℕ} (p : Plan n) {x y z : p.Port} {i j : Fin n}

theorem edge (x y : p.Port) : p.net.arc x y = true ↔ p.link x y := by simp

theorem eq (e : p.line x = p.line y) (h : p.tick x = p.tick y) : x = y :=
  Subtype.ext (Prod.ext e (Fin.ext h))

theorem line_tip (i : Fin n) : p.line (p.tip i) = i := rfl
theorem tick_tip (i : Fin n) : p.tick (p.tip i) = n := rfl
theorem line_head (i : Fin n) : p.line (p.head i) = i := (p.exists_start i).choose_spec.1
theorem start_head (i : Fin n) : p.start (p.head i) := (p.exists_start i).choose_spec.2

theorem start_eq (h : p.start x) (e : p.line x = i) : x = p.head i :=
  p.eq (e.trans (p.line_head _).symm)
    (le_antisymm (h _ ((p.line_head i).trans e.symm))
      (p.start_head i x (e.trans (p.line_head _).symm)))

theorem branch_gt {t : ℕ} (hb : p.val.branch i t) : (p.val.born i).val < t ∧ t < n := by
  obtain ⟨j,hj,rfl⟩ := hb
  exact ⟨p.property.2.1 _ _ hj,(p.val.born j).isLt⟩

theorem born_le (x : p.Port) : (p.val.born (p.line x)).val ≤ p.tick x := by
  rcases x.property with h|h|h
  · exact (p.val.born (p.line x)).isLt.le.trans h.ge
  · exact (p.branch_gt h).1.le
  exact h.2.le

theorem tip_le (x : p.Port) : p.tick x ≤ n := Nat.le_of_lt_succ x.val.2.isLt

theorem create (i : Fin n) {t : ℕ} (h : p.val.branch i t) :
    ∃ x : p.Port, p.line x = i ∧ p.tick x = t :=
  ⟨⟨(i,⟨t,Nat.lt_succ_of_lt (p.branch_gt h).2⟩),Or.inr (Or.inl h)⟩,rfl,rfl⟩

theorem merge_head (h : p.val.merge i) :
    p.tick (p.head i) = (p.val.born i).val := by
  let m : p.Port := ⟨(i,(p.val.born i).castSucc),Or.inr (Or.inr ⟨h,rfl⟩)⟩
  have he := p.start_head i m (p.line_head _).symm
  have hi := p.born_le (p.head i)
  rw [p.line_head] at hi
  exact le_antisymm he hi

theorem merge_iff (x : p.Port) :
    p.tick x = (p.val.born (p.line x)).val ↔ p.start x ∧ p.val.merge (p.line x) := by
  constructor
  · intro he
    refine ⟨fun y hy => ?_,?_⟩
    · rw [he,← hy];exact p.born_le _
    rcases x.property with h|h|h
    · exact ((p.val.born (p.line x)).isLt.ne (he.symm.trans h)).elim
    · exact ((p.branch_gt h).1.ne he.symm).elim
    exact h.1
  · rintro ⟨h,m⟩
    exact (congrArg p.tick (p.start_eq h rfl)).trans (p.merge_head m)

theorem along_not_start (h : p.along x y) : ¬p.start y :=
  fun s => h.2.1.not_ge (s x h.1)

theorem out_line (h : p.tick x < n) : ∃ y, p.along x y := by
  let t := (p.row (p.line x)).filter (fun y => p.tick x < p.tick y)
  have hn : t.Nonempty :=
    ⟨p.tip (p.line x),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,h⟩⟩
  obtain ⟨y,hy,hm⟩ := exists_min_image t p.tick hn
  obtain ⟨hr,ht⟩ := mem_filter.mp hy
  exact ⟨y,(mem_filter.mp hr).2.symm,ht,fun z he hz =>
    hm _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,hz⟩)⟩

theorem in_line (h : ¬p.start x) : ∃ y, p.along y x := by
  unfold start at h
  push Not at h
  obtain ⟨z,hz,hl⟩ := h
  let t := (p.row (p.line x)).filter (fun y => p.tick y < p.tick x)
  have hn : t.Nonempty :=
    ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hz⟩,hl⟩⟩
  obtain ⟨y,hy,hm⟩ := exists_max_image t p.tick hn
  obtain ⟨hr,ht⟩ := mem_filter.mp hy
  have he := (mem_filter.mp hr).2
  refine ⟨y,he,ht,fun w hw hh => le_of_not_gt fun h => hh.not_ge ?_⟩
  exact hm _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hw.trans he⟩,h⟩)

theorem cross_exists (s : p.start x) (e : p.val.feed i (p.line x) = true) :
    ∃ y, p.line y = i ∧ p.cross y x := by
  obtain ⟨y,hy,hj⟩ := p.create i ⟨p.line x,e,rfl⟩
  exact ⟨y,hy,hy.symm ▸ e,hj.symm,s⟩

theorem cross_ne (h : p.cross x y) : p.line x ≠ p.line y :=
  fun e => (p.property.2.1 _ _ h.1).ne (congrArg p.val.born e)

theorem cross_out (h : p.val.branch (p.line x) (p.tick x)) : ∃ y, p.cross x y := by
  obtain ⟨j,hj,he⟩ := h
  exact ⟨p.head j,by rw [p.line_head];exact hj,by rw [p.line_head];exact he,p.start_head _⟩

theorem no_feed_root (i : Fin n) : p.val.feed i p.val.root ≠ true := by
  intro h
  have a : (p.val.born i).val < (p.val.born p.val.root).val := p.property.2.1 _ _ h
  rw [p.property.1] at a
  omega

theorem no_entry (y : p.Port) : ¬p.link y p.net.root := by
  rintro (h|h)
  · exact p.along_not_start h (p.start_head _)
  exact p.no_feed_root _ (by rw [← p.line_head p.val.root];exact h.1)

theorem entry (h : x ≠ p.net.root) : ∃ y, p.link y x := by
  by_cases hs : p.start x
  · have hne : p.line x ≠ p.val.root := fun e => h (p.start_eq hs e)
    obtain ⟨i,hi⟩ := p.property.2.2 _ hne
    obtain ⟨y,_,hy⟩ := p.cross_exists hs hi
    exact ⟨y,Or.inr hy⟩
  obtain ⟨y,hy⟩ := p.in_line hs
  exact ⟨y,Or.inl hy⟩

end Plan

end NetworkNodalBoundsChallenge
