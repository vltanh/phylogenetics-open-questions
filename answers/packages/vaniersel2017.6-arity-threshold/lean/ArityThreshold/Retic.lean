module
public import ArityThreshold.Cover
@[expose] public noncomputable section
namespace ArityThreshold
open scoped Classical
open Finset Relation

def Multi {s : ℕ} (E : Edges s) (v : Fin s) :=
  ∃ p q, E p v ∧ E q v ∧ p ≠ q

theorem Multi.back {s : ℕ} {E F : Edges s} {b : Fin s}
    (h : Reach suppress E F) (x : Multi F b) : Multi E b := by
  induction h with
  | refl => exact x
  | tail _ step ih =>
    apply ih
    obtain ⟨p,v,q,_,_,_,_,out,f⟩ := step
    obtain ⟨a,c,ab,cb,ac⟩ := x
    obtain ⟨av,_,ha⟩ := (f _ _).mp ab
    obtain ⟨cv,_,hc⟩ := (f _ _).mp cb
    rcases ha with e|⟨ap,bq⟩ <;> rcases hc with g|⟨cp,bq'⟩
    · exact ⟨a,c,e,g,ac⟩
    · exact ⟨a,v,e,(out _).mpr bq',av⟩
    · exact ⟨c,v,g,(out _).mpr bq,cv⟩
    exact False.elim (ac (ap.trans cp.symm))

theorem marked_bound {n k d : ℕ} (M : Net n) (C : Net k) (E F : Edges M.size)
    (f : Fin C.size ↪ Fin M.size) (sub : ∀ a b, E a b → M.edge a b)
    (h : Reach suppress E F) (keep : ∀ a b, C.edge a b → F (f a) (f b))
    (r : Fin d ↪ Fin M.size) (ret : ∀ i, r i ∈ joins M)
    (apart : ∀ i v, f v ≠ r i) :
    (joins C).card + d ≤ (joins M).card := by
  have left : (joins C).image f ⊆ joins M := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    obtain ⟨a,b,u,t,g⟩ := degree_pair (mem_filter.mp hw).2
    obtain ⟨p,q,pe,qe,ne⟩ := Multi.back h (b := f w)
      ⟨f a,f b,keep a w u,keep b w t,fun e => g (f.injective e)⟩
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [deg_eq]
    exact one_lt_card_iff.mpr ⟨p,q,mem_filter.mpr ⟨mem_univ _,sub p _ pe⟩,
      mem_filter.mpr ⟨mem_univ _,sub q _ qe⟩,ne⟩
  have right : univ.image r ⊆ joins M := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact ret _
  have dis : Disjoint ((joins C).image f) (univ.image r) := by
    apply disjoint_left.mpr
    intro v h₁ h₂
    obtain ⟨a,_,rfl⟩ := mem_image.mp h₁
    obtain ⟨i,_,e⟩ := mem_image.mp h₂
    exact apart i a e.symm
  have le := card_le_card (union_subset left right)
  rwa [card_union_of_disjoint dis,card_image_of_injective _ f.injective,
    card_image_of_injective _ r.injective,card_univ,Fintype.card_fin] at le

theorem restriction_joins {n k : ℕ} (M : Net n) (C : Net k) (e : Fin k ↪ Fin n)
    (h : Subnet M e C) : (joins C).card ≤ (joins M).card := by
  obtain ⟨s,F,_,_,seq,f,_,_,g⟩ := h
  let r : Fin 0 ↪ Fin M.size := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  exact marked_bound M C _ F f (fun _ _ x => x.2.1) seq
    (fun a b t => (g _ _).mpr ⟨a,b,rfl,rfl,t⟩) r (fun i => i.elim0) (fun i => i.elim0)

end ArityThreshold
