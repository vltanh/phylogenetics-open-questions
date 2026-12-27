module
public import LevelTwoWern.Moore
public import LevelTwoWern.Counting
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset
open scoped Classical

private lemma has_contact {N : Network} {x : ℕ} :
    (∃ e ∈ N.contacts, Incident e x) ↔ ∃ y, ContactAdj N x y := by
  constructor
  · rintro ⟨⟨u,w⟩,e,hu|hw⟩
    · change u = x at hu
      subst u
      exact ⟨w,.inl e⟩
    · change w = x at hw
      subst w
      exact ⟨u,.inr e⟩
  · rintro ⟨y,e|e⟩
    · exact ⟨(x,y),e,.inl rfl⟩
    · exact ⟨(y,x),e,.inr rfl⟩

lemma contact_out {N : Network} (v : Valid N) {x y : ℕ} (c : ContactAdj N x y) :
    Outdegree N x = 1 := by
  have hx := ((adj_split v x y).mpr (.inr c)).1
  obtain ⟨e,he,inc⟩ := has_contact.mpr ⟨y,c⟩
  have n : x ∉ N.leaves := by
    have ok := v.2.2.2.1 e he
    rcases inc with rfl|rfl
    · exact ok.1
    · exact ok.2.1
  rcases v.2.2.2.2.2.2.2.2.2.1 x (mem_sdiff.mpr ⟨hx,n⟩) with ⟨_,d⟩ | ⟨bad,_⟩
  · exact d
  · exact (bad e he inc).elim

lemma contact_unique {N : Network} (v : Valid N) {x y z : ℕ}
    (c : ContactAdj N x y) (d : ContactAdj N x z) : y = z := by
  have same {e f : Arc} (he : e ∈ N.contacts) (hf : f ∈ N.contacts)
      (se : Incident e x) (sf : Incident f x) : e = f := by
    by_contra ne
    exact v.2.2.2.2.1 e he f hf ne ⟨x,se,sf⟩
  rcases c with e|e <;> rcases d with f|f
  · exact congrArg Prod.snd (same e f (.inl rfl) (.inl rfl))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (same e f (.inl rfl) (.inr rfl))
    rfl
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (same e f (.inr rfl) (.inl rfl))
    rfl
  · exact congrArg Prod.fst (same e f (.inr rfl) (.inr rfl))

private lemma contact_count {N : Network} (v : Valid N) {x : ℕ}
    (hx : x ∈ N.vertices.erase N.root) :
    Outdegree N x + ((N.vertices.erase N.root).filter (ContactAdj N x)).card =
      if x ∈ N.leaves then 0 else 2 := by
  by_cases h : ∃ y, ContactAdj N x y
  · obtain ⟨y,c⟩ := h
    have single : (N.vertices.erase N.root).filter (ContactAdj N x) = {y} := by
      ext z
      rw [mem_filter,mem_singleton]
      exact ⟨fun g => contact_unique v g.2 c,by
        rintro rfl
        exact ⟨((adj_split v x _).mpr (.inr c)).2.1,c⟩⟩
    rw [single,card_singleton,contact_out v c]
    have nl : x ∉ N.leaves := fun l => zero_ne_one
      ((v.2.2.2.2.2.2.2.2.1 x l).symm.trans (contact_out v c))
    rw [ite_eq_right nl]
  · have empty : (N.vertices.erase N.root).filter (ContactAdj N x) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun y e => h ⟨y,(mem_filter.mp e).2⟩
    rw [empty,card_empty,add_zero]
    split
    · next l => exact v.2.2.2.2.2.2.2.2.1 x l
    next nl =>
      have d := v.2.2.2.2.2.2.2.2.2.1 x (mem_sdiff.mpr ⟨hx,nl⟩)
      exact (d.resolve_left fun p => h (has_contact.mp p.1)).2

private lemma child_count (N : Network) (x : ℕ) :
    ((N.genetic.filter (fun e => e.1 = x)).image Prod.snd).card = Outdegree N x := by
  unfold Outdegree
  apply card_image_of_injOn
  rintro ⟨a,b⟩ ha ⟨u,w⟩ hu he
  exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hu).2.symm) he

private lemma child_mem (N : Network) (x y : ℕ) :
    y ∈ (N.genetic.filter (fun e => e.1 = x)).image Prod.snd ↔ (x,y) ∈ N.genetic := by
  simp only [mem_image,Prod.exists,mem_filter]
  constructor
  · rintro ⟨u,w,⟨e,rfl⟩,rfl⟩
    exact e
  · exact fun e => ⟨x,y,⟨e,rfl⟩,rfl⟩

private lemma child_vertex {N : Network} (v : Valid N) {x y : ℕ} (e : (x,y) ∈ N.genetic) :
    y ∈ N.vertices.erase N.root := by
  exact mem_erase.mpr ⟨fun eq => v.2.2.2.2.2.1 x (eq ▸ e),(vgen v e).2.1⟩

private lemma upper_neighbor {N : Network} (v : Valid N) {x : ℕ}
    (hx : x ∈ N.vertices.erase N.root) :
    ∃ u, (x,u) ∉ N.genetic ∧ ∀ y, BackboneAdj N x y ↔ y = u ∨ (x,y) ∈ N.genetic := by
  have parent := v.2.2.2.2.2.2.1
  have below {y : ℕ} (g : (x,y) ∈ N.genetic) : BackboneAdj N x y :=
    ⟨hx,child_vertex v g,(vgen v g).2.2,.inl g⟩
  obtain ⟨p,gp,unique⟩ := parent x hx
  by_cases h : p = N.root
  · subst p
    let children := (N.genetic.filter (fun e => e.1 = N.root)).image Prod.snd
    have mem (y : ℕ) : y ∈ children ↔ (N.root,y) ∈ N.genetic := child_mem N _ y
    have one : (children.erase x).card = 1 := by
      rw [card_erase_of_mem ((mem x).mpr gp),child_count,v.2.2.2.2.2.2.2.1]
    obtain ⟨u,hu⟩ := card_eq_one.mp one
    have other (y : ℕ) : y = u ↔ y ≠ x ∧ (N.root,y) ∈ N.genetic := by
      rw [← mem_singleton,← hu,mem_erase,mem]
    obtain ⟨ne,ru⟩ := (other u).mp rfl
    refine ⟨u,fun gu => (mem_erase.mp hx).1 ((parent u (child_vertex v gu)).unique gu ru),?_⟩
    intro y
    constructor
    · intro e
      rcases e.2.2.2 with g|g|⟨_,g⟩
      · exact .inr g
      · exact ((mem_erase.mp e.2.1).1 (unique y g)).elim
      · exact .inl ((other y).mpr ⟨e.2.2.1.symm,g⟩)
    · rintro (rfl|g)
      · exact ⟨hx,child_vertex v ru,ne.symm,.inr (.inr ⟨gp,ru⟩)⟩
      · exact below g
  · obtain ⟨time,inc,_⟩ := v.2.2.2.2.2.2.2.2.2.2
    refine ⟨p,fun e => (inc (p,x) gp).not_ge (inc (x,p) e).le,?_⟩
    intro y
    constructor
    · intro e
      rcases e.2.2.2 with g|g|⟨g,_⟩
      · exact .inr g
      · exact .inl (unique y g)
      · exact (h (unique N.root g).symm).elim
    · rintro (rfl|g)
      · exact ⟨hx,mem_erase.mpr ⟨h,(vgen v gp).1⟩,(vgen v gp).2.2.symm,.inr (.inl gp)⟩
      · exact below g

lemma backbone_degree {N : Network} (v : Valid N) {x : ℕ} (hx : x ∈ N.vertices.erase N.root) :
    ((N.vertices.erase N.root).filter (BackboneAdj N x)).card = Outdegree N x + 1 := by
  obtain ⟨u,nu,adj⟩ := upper_neighbor v hx
  have eq : (N.vertices.erase N.root).filter (BackboneAdj N x) =
      insert u ((N.genetic.filter (fun e => e.1 = x)).image Prod.snd) := by
    ext y
    rw [mem_filter,mem_insert,child_mem,← adj]
    exact and_iff_right_of_imp fun e => e.2.1
  rw [eq,card_insert_of_notMem (fun e => nu ((child_mem _ _ _).mp e)),child_count]

theorem network_degree (N : Network) (v : Valid N) (s : SimpleSuppression N)
    (x : ℕ) (hx : x ∈ N.vertices.erase N.root) :
    (neighbors N (N.vertices.erase N.root) x).card = if x ∈ N.leaves then 1 else 3 := by
  let B := N.vertices.erase N.root
  have eq : neighbors N B x = B.filter (BackboneAdj N x) ∪ B.filter (ContactAdj N x) := by
    ext y
    rw [mem_neighbors,mem_union,mem_filter,mem_filter,adj_split v]
    tauto
  have sep : Disjoint (B.filter (BackboneAdj N x)) (B.filter (ContactAdj N x)) :=
    disjoint_left.mpr fun _ h g => no_overlap v s (mem_filter.mp h).2 (mem_filter.mp g).2
  rw [eq,card_union_of_disjoint sep,backbone_degree v hx]
  have count := contact_count v hx
  unfold B
  rw [Nat.add_right_comm, count]
  split <;> rfl

end LevelTwoWern
