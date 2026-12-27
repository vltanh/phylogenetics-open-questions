module

public import FixedTreeParsimony.Restriction

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

namespace Graft

abbrev Trail := ℕ → List Vertex

def strand (s : Trail) (a : ℕ) (z : Vertex) (x : ℕ) : Finset Arc :=
  line (if x = a then z else recv x) (s x ++ [.inr x])

def part (s : Trail) (a : ℕ) (z : Vertex) (e : Arc) (x : ℕ) : Prop :=
  (x ≠ a ∧ e = event x) ∨ e ∈ strand s a z x

/-- Each representative has a strand of donors. The root strand starts at an
external vertex. Every other strand starts at its own recipient. -/
structure Plan (L : Finset ℕ) (a : ℕ) (d : Draw) (s : Trail) : Prop where
  lead : a ∈ L
  clean : d.clean
  nd : d.nodes.Nodup
  nodes : ∀ v, v ∈ d.nodes ↔ ∃ x ∈ L,
    v = .inr x ∨ (x ≠ a ∧ (v = donor x ∨ v = recv x))
  mids : ∀ v, v ∈ d.mids ↔ ∃ x ∈ L, x ≠ a ∧ v = recv x
  free : ∀ x ∈ L, (s x).Nodup
  distinct : ∀ x ∈ L, ∀ y ∈ L, ∀ v ∈ s x, v ∈ s y → x = y
  donors : ∀ v, (∃ x ∈ L, v ∈ s x) ↔ ∃ i ∈ L, i ≠ a ∧ v = donor i
  arcs : ∀ z e, e ∈ insert (z,d.top) d.arcs ↔ ∃ x ∈ L, part s a z e x

variable {L K : Finset ℕ} {a b x : ℕ} {d h : Draw} {s t : Trail}

theorem Plan.origin (p : Plan L a d s) {x v} (hx : x ∈ L) (hv : v ∈ s x) :
    ∃ i ∈ L, i ≠ a ∧ v = donor i := (p.donors _).mp ⟨_,hx,hv⟩

theorem Plan.tip (x : ℕ) : Plan {x} x (.tip x) (fun _ => []) := by
  constructor <;> simp [Draw.clean,Draw.nodes,Draw.mids,Draw.top,Draw.arcs,part,strand]

theorem Plan.excl (p : Plan L a d s) (q : Plan K b h t) (hd : Disjoint L K)
    {v} (hv : v ∈ d.nodes) : v ∉ h.nodes := by
  intro hw
  obtain ⟨x,hx,hv⟩ := (p.nodes _).mp hv
  obtain ⟨y,hy,hw⟩ := (q.nodes _).mp hw
  have hne : x ≠ y := fun e => disjoint_left.mp hd hx (e.symm ▸ hy)
  simp only [donor,recv] at hv hw
  rcases hv with rfl|⟨_,rfl|rfl⟩ <;> simp [hne] at hw

theorem Plan.forbid (p : Plan L a d s) {i} (h : i ∈ L → i = a) :
    donor i ∉ d.nodes ∧ recv i ∉ d.nodes := by
  rw [p.nodes,p.nodes]
  simp [donor,recv]
  exact h

def combine (L : Finset ℕ) (a b : ℕ) (s t : Trail) : Trail :=
  fun x => if x = a then donor b :: s x else if x ∈ L then s x else t x

theorem mix_left (hx : x ∈ L) :
    combine L a b s t x = if x = a then donor b :: s x else s x := by simp [combine,hx]

theorem mix_right (hd : Disjoint L K) (ha : a ∈ L) (hx : x ∈ K) :
    combine L a b s t x = t x := by
  have hn : x ∉ L := disjoint_right.mp hd hx
  have ne : x ≠ a := fun e => hn (e.symm ▸ ha)
  simp [combine,hn,ne]

theorem mix_nodes (p : Plan L a d s) (_q : Plan K b h t) (hd : Disjoint L K)
    (v : Vertex) :
    (∃ x ∈ L ∪ K, v ∈ combine L a b s t x) ↔
      v = donor b ∨ (∃ x ∈ L, v ∈ s x) ∨ (∃ x ∈ K, v ∈ t x) := by
  constructor
  · rintro ⟨x,hx,hv⟩
    rcases mem_union.mp hx with hx|hx
    · rw [mix_left hx] at hv
      split at hv
      · exact (List.mem_cons.mp hv).imp_right (fun h => Or.inl ⟨_,hx,h⟩)
      · exact Or.inr (Or.inl ⟨_,hx,hv⟩)
    · exact Or.inr (Or.inr ⟨_,hx,by rwa [mix_right hd p.lead hx] at hv⟩)
  · rintro (rfl|⟨x,hx,hv⟩|⟨x,hx,hv⟩)
    · exact ⟨_,mem_union_left _ p.lead,by simp [combine]⟩
    · exact ⟨_,mem_union_left _ hx,by rw [mix_left hx]; split <;> simp [hv]⟩
    · exact ⟨_,mem_union_right _ hx,by rwa [mix_right hd p.lead hx]⟩

theorem omit_one {P : ℕ → Prop} (hb : b ∈ K) (hd : Disjoint L K) (ha : a ∈ L) :
    (∃ i ∈ L ∪ K, i ≠ a ∧ P i) ↔
      P b ∨ (∃ i ∈ L, i ≠ a ∧ P i) ∨ (∃ i ∈ K, i ≠ b ∧ P i) := by
  have ne {i} (hi : i ∈ K) : i ≠ a := fun r => disjoint_left.mp hd ha (r ▸ hi)
  constructor
  · rintro ⟨i,hi,hn,h⟩
    rcases mem_union.mp hi with hi|hi
    · exact Or.inr (Or.inl ⟨_,hi,hn,h⟩)
    by_cases r : i = b
    · exact Or.inl (r ▸ h)
    · exact Or.inr (Or.inr ⟨_,hi,r,h⟩)
  · rintro (h|⟨i,hi,hn,h⟩|⟨i,hi,_,h⟩)
    · exact ⟨_,mem_union_right _ hb,ne hb,h⟩
    · exact ⟨_,mem_union_left _ hi,hn,h⟩
    · exact ⟨_,mem_union_right _ hi,ne hi,h⟩

theorem mix_cases (p : Plan L a d s) (q : Plan K b h t) (hd : Disjoint L K)
    {x v} (hx : x ∈ L ∪ K) (hv : v ∈ combine L a b s t x) :
    x = a ∧ v = donor b ∨ (x ∈ L ∧ v ∈ s x ∧ v ≠ donor b ∧ v ∈ d.nodes) ∨
    (x ∈ K ∧ v ∈ t x ∧ v ≠ donor b ∧ v ∈ h.nodes) := by
  rcases mem_union.mp hx with hx|hx
  · rw [mix_left hx] at hv
    have hh : v ∈ s x → v ∈ d.nodes := by
      intro h
      obtain ⟨i,hi,hn,rfl⟩ := p.origin hx h
      exact (p.nodes _).mpr ⟨_,hi,Or.inr ⟨hn,Or.inl rfl⟩⟩
    have he := (p.forbid (i := b) (fun h => (disjoint_right.mp hd q.lead h).elim)).1
    split at hv
    · rcases List.mem_cons.mp hv with rfl|hv
      · exact Or.inl ⟨by assumption,rfl⟩
      · exact Or.inr (Or.inl ⟨hx,hv,fun eq => he (eq ▸ hh hv),hh hv⟩)
    · exact Or.inr (Or.inl ⟨hx,hv,fun eq => he (eq ▸ hh hv),hh hv⟩)
  rw [mix_right hd p.lead hx] at hv
  obtain ⟨i,hi,hn,rfl⟩ := q.origin hx hv
  exact Or.inr (Or.inr ⟨hx,hv,by simp [donor,hn],
    (q.nodes _).mpr ⟨_,hi,Or.inr ⟨hn,Or.inl rfl⟩⟩⟩)

theorem mix_distinct (p : Plan L a d s) (q : Plan K b h t) (hd : Disjoint L K)
    {x y v} (hx : x ∈ L ∪ K) (hy : y ∈ L ∪ K)
    (hv : v ∈ combine L a b s t x) (hw : v ∈ combine L a b s t y) : x = y := by
  rcases mix_cases p q hd hx hv with ⟨hx,hv⟩|⟨hx,hv,hn,hu⟩|⟨hx,hv,hn,hu⟩ <;>
    rcases mix_cases p q hd hy hw with ⟨hy,hw⟩|⟨hy,hw,hm,hz⟩|⟨hy,hw,hm,hz⟩ <;>
    try contradiction
  · exact hx.trans hy.symm
  · exact p.distinct _ hx _ hy _ hv hw
  · exact (p.excl q hd hu hz).elim
  · exact (p.excl q hd hz hu).elim
  · exact q.distinct _ hx _ hy _ hv hw

theorem mix_arcs (p : Plan L a d s) (q : Plan K b h t) (hd : Disjoint L K)
    (z : Vertex) (e : Arc) :
    (∃ x ∈ L ∪ K, part (combine L a b s t) a z e x) ↔
      e = (z,donor b) ∨ e ∈ insert (donor b,d.top) d.arcs ∨
      e = event b ∨ e ∈ insert (recv b,h.top) h.arcs := by
  have h1 {x} (hx : x ∈ L) :
      part (combine L a b s t) a z e x ↔
      (x = a ∧ e = (z,donor b)) ∨ part s a (donor b) e x := by
    by_cases h : x = a
    · subst x
      simp [part,strand,combine]
    · simp [part,strand,mix_left hx,h]
  have h2 {x} (hx : x ∈ K) :
      part (combine L a b s t) a z e x ↔
      (x = b ∧ e = event b) ∨ part t b (recv b) e x := by
    have hn : x ≠ a := fun eq => disjoint_left.mp hd p.lead (eq ▸ hx)
    by_cases h : x = b
    · subst x
      simp [part,strand,mix_right hd p.lead hx,hn]
    · simp [part,strand,mix_right hd p.lead hx,hn,h]
  rw [p.arcs,q.arcs]
  constructor
  · rintro ⟨x,hx,he⟩
    rcases mem_union.mp hx with hx|hx
    · rcases (h1 hx).mp he with ⟨_,he⟩|he
      · exact Or.inl he
      · exact Or.inr (Or.inl ⟨_,hx,he⟩)
    · rcases (h2 hx).mp he with ⟨_,he⟩|he
      · exact Or.inr (Or.inr (Or.inl he))
      · exact Or.inr (Or.inr (Or.inr ⟨_,hx,he⟩))
  · rintro (he|⟨x,hx,he⟩|he|⟨x,hx,he⟩)
    · exact ⟨_,mem_union_left _ p.lead,(h1 p.lead).mpr (Or.inl ⟨rfl,he⟩)⟩
    · exact ⟨_,mem_union_left _ hx,(h1 hx).mpr (Or.inr he)⟩
    · exact ⟨_,mem_union_right _ q.lead,(h2 q.lead).mpr (Or.inl ⟨rfl,he⟩)⟩
    · exact ⟨_,mem_union_right _ hx,(h2 hx).mpr (Or.inr he)⟩

theorem Plan.merge (p : Plan L a d s) (q : Plan K b h t) (hd : Disjoint L K) :
    Plan (L ∪ K) a (.join (donor b) [] d [recv b] h) (combine L a b s t) := by
  have he := p.forbid (i := b) (fun h => (disjoint_right.mp hd q.lead h).elim)
  have hf := q.forbid (i := b) (fun _ => rfl)
  constructor
  · exact mem_union_left _ p.lead
  · simp [Draw.clean,donor,recv,p.clean,q.clean]
  · simp only [Draw.nodes,List.nil_append,List.cons_append,List.nodup_cons,List.nodup_append,
      List.mem_append,List.mem_cons]
    refine ⟨by simp [he.1,hf.1]; simp [donor,recv],p.nd,⟨hf.2,q.nd⟩,?_⟩
    intro u hu v hv eq
    subst u
    rcases hv with rfl|hv
    · exact he.2 hu
    · exact p.excl q hd hu hv
  · intro v
    have h1 (J : Finset ℕ) (c : ℕ) :
        (∃ x ∈ J, v = .inr x ∨ (x ≠ c ∧ (v = donor x ∨ v = recv x))) ↔
        (∃ x ∈ J, v = .inr x) ∨ (∃ x ∈ J, x ≠ c ∧ (v = donor x ∨ v = recv x)) := by
      grind
    have h2 : (∃ x ∈ L ∪ K, v = .inr x) ↔ (∃ x ∈ L, v = .inr x) ∨ (∃ x ∈ K, v = .inr x) := by
      simp only [mem_union]
      grind
    simp only [Draw.nodes,List.nil_append,List.cons_append,List.mem_append,List.mem_cons,
      p.nodes,q.nodes,h1,h2]
    rw [omit_one q.lead hd p.lead]
    simp only [or_assoc,or_left_comm]
  · intro v
    simp only [Draw.mids,List.nil_append,List.cons_append,List.mem_append,List.mem_cons,
      p.mids,q.mids]
    rw [omit_one q.lead hd p.lead]
    simp only [or_left_comm]
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · rw [mix_left hx]
      split
      · refine List.nodup_cons.mpr ⟨?_,p.free _ hx⟩
        intro h
        obtain ⟨i,hi,_,he⟩ := p.origin hx h
        simp [donor] at he
        exact disjoint_right.mp hd q.lead (he.symm ▸ hi)
      · exact p.free _ hx
    · rw [mix_right hd p.lead hx]
      exact q.free _ hx
  · exact fun _ hx _ hy _ => mix_distinct p q hd hx hy
  · intro v
    rw [mix_nodes p q hd,p.donors,q.donors,omit_one q.lead hd p.lead]
  · intro z e
    rw [mix_arcs p q hd]
    simp [Draw.arcs,Draw.top,event,or_assoc,or_left_comm]

theorem Plan.swap {x y : List Vertex} {u : Vertex}
    (p : Plan L a (.join u x d y h) s) :
    Plan L a (.join u y h x d) s := by
  have he : (Draw.join u y h x d).nodes.Perm (Draw.join u x d y h).nodes :=
    List.Perm.cons _ List.perm_append_comm
  refine ⟨p.lead,?_,he.nodup_iff.mpr p.nd,fun v => he.mem_iff.trans (p.nodes v),
    ?_,p.free,p.distinct,p.donors,?_⟩
  · obtain ⟨h1,h2,h3,h4,h5⟩ := p.clean
    exact ⟨h1,h3,h2,h5,h4⟩
  · intro v
    rw [←p.mids]
    exact List.perm_append_comm.mem_iff
  · intro z e
    rw [←p.arcs,Draw.arcs,Draw.arcs,union_comm]
    rfl

theorem label_nonempty (t : Tree) : ∃ x, x ∈ leafLabels t := by
  induction t with
  | leaf x => exact ⟨x,by simp [leafLabels]⟩
  | fork l r ih _ =>
    obtain ⟨x,hx⟩ := ih
    exact ⟨x,List.mem_append_left _ hx⟩

theorem draw (T : Tree) (hn : (leafLabels T).Nodup) (ha : a ∈ leafLabels T) :
    ∃ d s, d.erase = T ∧ Plan (leafLabels T).toFinset a d s := by
  induction T generalizing a with
  | leaf x =>
    simp [leafLabels] at ha
    subst a
    exact ⟨.tip x,_,rfl,by simpa [leafLabels] using Plan.tip x⟩
  | fork l r il ir =>
    obtain ⟨hl,hr,hd⟩ := List.nodup_append.mp hn
    have hdis : Disjoint (leafLabels l).toFinset (leafLabels r).toFinset := by
      simp only [disjoint_left,List.mem_toFinset]
      exact fun _ h h' => hd _ h _ h' rfl
    rw [leafLabels,List.toFinset_append]
    rcases List.mem_append.mp ha with h|h
    · obtain ⟨b,hb⟩ := label_nonempty r
      obtain ⟨d,s,rfl,p⟩ := il hl h
      obtain ⟨u,t,rfl,q⟩ := ir hr hb
      exact ⟨_,_,rfl,p.merge q hdis⟩
    · obtain ⟨b,hb⟩ := label_nonempty l
      obtain ⟨d,s,rfl,p⟩ := ir hr h
      obtain ⟨u,t,rfl,q⟩ := il hl hb
      rw [union_comm]
      exact ⟨_,_,rfl,(p.merge q hdis.symm).swap⟩

end Graft

end
end FixedTreeParsimony
