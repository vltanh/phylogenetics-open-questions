module
public import LevelTwoWern.Scaffold
public import LevelTwoWern.Validity
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Filter
open scoped Classical

lemma genetic_card (N : Network) (v : Valid N) :
    N.genetic.card = (N.vertices.erase N.root).card := by
  obtain ⟨_,_,ar,_,_,root,pa,_⟩ := v
  refine card_bij (fun e _ => e.2) ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    refine mem_erase.mpr ⟨?_,(ar _ (mem_union_left _ h)).2.1⟩
    intro hy
    change y = N.root at hy
    subst y
    exact root _ h
  · rintro ⟨x,y⟩ hx ⟨a,b⟩ ha (he : y = b)
    subst b
    have hy : y ∈ N.vertices.erase N.root := mem_erase.mpr
      ⟨fun eq => root x (eq ▸ hx),(ar _ (mem_union_left _ hx)).2.1⟩
    exact Prod.ext ((pa y hy).unique hx ha) rfl
  · intro y hy
    obtain ⟨x,hx,_⟩ := pa y hy
    exact ⟨(x,y),hx,rfl⟩

lemma branch_card (N : Network) (v : Valid N) :
    (Branches N).card + 2 = N.leaves.card := by
  have hg := genetic_card N v
  have hr := v.1
  have hl : N.leaves ⊆ N.vertices := fun _ h => (mem_erase.mp (v.2.1 h)).2
  have hb : Branches N ⊆ N.vertices := by
    intro x hx
    exact (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).2
  have out : ∑ x ∈ N.vertices, Outdegree N x = N.genetic.card := by
    symm
    exact card_eq_sum_card_fiberwise (f := Prod.fst) fun _ h =>
      (v.2.2.1 _ (mem_union_left _ h)).1
  obtain ⟨_,ls,_,_,_,_,_,d,dl,di,_⟩ := v
  have point (x : ℕ) (hx : x ∈ N.vertices) :
      Outdegree N x + (if x ∈ N.leaves then 1 else 0) =
      1 + (if x = N.root then 1 else 0) + (if x ∈ Branches N then 1 else 0) := by
    by_cases h : x ∈ N.leaves
    · simp [h,dl x h,(mem_erase.mp (ls h)).1,Branches]
    by_cases e : x = N.root
    · subst x
      simp [h,d,Branches]
    have hi : x ∈ N.vertices.erase N.root \ N.leaves := mem_sdiff.mpr ⟨mem_erase.mpr ⟨e,hx⟩,h⟩
    rcases di x hi with ⟨_,hd⟩|⟨_,hd⟩ <;> simp [Branches,hi,h,e,hd]
  have allsum := sum_congr (s₁ := N.vertices) (s₂ := N.vertices) rfl point
  simp only [sum_add_distrib,out,sum_boole,sum_const,smul_eq_mul,mul_one] at allsum
  rw [show N.vertices.filter (· ∈ N.leaves) = N.leaves by ext; simp; grind [Subset],
    show N.vertices.filter (· ∈ Branches N) = Branches N by ext; simp; grind [Subset]] at allsum
  have er := card_erase_add_one hr
  rw [show N.vertices.filter (· = N.root) = {N.root} by ext; simp; grind,card_singleton] at allsum
  simp only [Nat.cast_id] at allsum
  omega


lemma root_neighbor {N : Network} (v : Valid N) {x : ℕ} :
    RawAdj N x N.root ↔ (N.root,x) ∈ N.genetic := by
  obtain ⟨_,_,_,c,_,r,_⟩ := v
  refine ⟨?_,fun h => .inr (mem_union_left _ h)⟩
  rintro (h|h)
  · exact (mem_union.mp h).elim (fun g => (r x g).elim)
      (fun e => ((c _ e).2.2.2.1 rfl).elim)
  · exact (mem_union.mp h).elim id fun e => ((c _ e).2.2.1 rfl).elim

lemma adj_split {N : Network} (v : Valid N) (x y : ℕ) :
    UAdj N x y ↔ BackboneAdj N x y ∨ ContactAdj N x y := by
  have root (z : ℕ) : RawAdj N N.root z ↔ (N.root,z) ∈ N.genetic := by
    rw [← root_neighbor v]
    exact or_comm
  unfold UAdj BackboneAdj ContactAdj
  rw [root,root_neighbor v]
  have ct {u w} (h : (u,w) ∈ N.contacts) :
      u ∈ N.vertices.erase N.root ∧ w ∈ N.vertices.erase N.root ∧ u ≠ w := by
    obtain ⟨hu,hw,ne⟩ := vcon v h
    have m := v.2.2.2.1 _ h
    exact ⟨mem_erase.mpr ⟨m.2.2.1,hu⟩,mem_erase.mpr ⟨m.2.2.2.1,hw⟩,ne⟩
  have hxy := @ct x y
  have hyx := @ct y x
  simp only [RawAdj,mem_union]
  grind

lemma no_overlap {N : Network} (v : Valid N) (s : SimpleSuppression N)
    {x y : ℕ} (e : BackboneAdj N x y) (c : ContactAdj N x y) : False := by
  have hc := v.2.2.2.1
  rcases c with h|h
  · exact (e.2.2.2).elim (hc _ h).2.2.2.2.1
      fun r => r.elim (hc _ h).2.2.2.2.2 (s _ h)
  · exact (e.2.2.2).elim (hc _ h).2.2.2.2.2
      fun r => r.elim (hc _ h).2.2.2.2.1 (fun a => s _ h a.symm)

lemma edge_sum (N : Network) (v : Valid N) (s : SimpleSuppression N) (B : Finset ℕ) :
    (TreeEdges N B).card + (LinkEdges N B).card = (Edges N B).card := by
  have dis : Disjoint (TreeEdges N B) (LinkEdges N B) :=
    disjoint_left.mpr fun _ h e => no_overlap v s (mem_filter.mp h).2.2 (mem_filter.mp e).2.2
  rw [← card_union_of_disjoint dis]
  congr 1
  ext ⟨x,y⟩
  simp only [TreeEdges,LinkEdges,Edges,mem_union,mem_filter,adj_split v]
  tauto

lemma leaf_single {N : Network} (v : Valid N) {x : ℕ} (hx : x ∈ N.leaves)
    {y z : ℕ} (hy : UAdj N x y) (hz : UAdj N x z) : y = z := by
  have ⟨_,ls,_,c,_,_,pa,d,dl,_⟩ := v
  have raw (u : ℕ) (h : RawAdj N x u) : (u,x) ∈ N.genetic := by
    rcases h with h|h
    · rcases mem_union.mp h with e|e
      · have hd := dl _ hx
        unfold Outdegree at hd
        have inF : (x,u) ∈ N.genetic.filter (fun e => e.1 = x) := mem_filter.mpr ⟨e,rfl⟩
        rw [card_eq_zero.mp hd] at inF
        simp at inF
      · exact ((c _ e).1 hx).elim
    · exact (mem_union.mp h).elim id fun e => ((c _ e).2.1 hx).elim
  have uniq {i j : ℕ} (u : (i,x) ∈ N.genetic) (w : (j,x) ∈ N.genetic) := (pa _ (ls hx)).unique u w
  have root (u : ℕ) (h : RawAdj N N.root u) : (N.root,u) ∈ N.genetic :=
    (root_neighbor v).mp h.symm
  rcases hy.2.2.2 with p|p <;> rcases hz.2.2.2 with q|q
  · exact uniq (raw _ p) (raw _ q)
  · exact ((mem_erase.mp hy.2.1).1 (uniq (raw _ p) (raw _ q.1))).elim
  · exact ((mem_erase.mp hz.2.1).1 (uniq (raw _ q) (raw _ p.1))).elim
  · let t := N.genetic.filter fun e => e.1 = N.root
    have ix : (N.root,x) ∈ t := mem_filter.mpr ⟨raw _ p.1,rfl⟩
    have iy : (N.root,y) ∈ t := mem_filter.mpr ⟨root _ p.2,rfl⟩
    have iz : (N.root,z) ∈ t := mem_filter.mpr ⟨root _ q.2,rfl⟩
    have one : (t.erase (N.root,x)).card = 1 := by
      change t.card = 2 at d
      rw [card_erase_of_mem ix,d]
    have mem1 : (N.root,y) ∈ t.erase (N.root,x) := mem_erase.mpr
      ⟨fun h => hy.2.2.1 (congrArg Prod.snd h.symm),iy⟩
    have mem2 : (N.root,z) ∈ t.erase (N.root,x) := mem_erase.mpr
      ⟨fun h => hz.2.2.1 (congrArg Prod.snd h.symm),iz⟩
    obtain ⟨e,he⟩ := card_eq_one.mp one
    rw [he,mem_singleton] at mem1 mem2
    exact congrArg Prod.snd (mem1.trans mem2.symm)

end LevelTwoWern
