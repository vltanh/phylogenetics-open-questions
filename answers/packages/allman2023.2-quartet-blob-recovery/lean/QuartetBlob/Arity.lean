module

public import QuartetBlob.Structure
public import QuartetBlob.Length

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

open Finset

variable {cap a b k : ℕ} {P : Drawing}

def Terminal (P : Drawing) (d : Chord) := ∀ z ∈ P, encloses d z → z = d

def Branches (P : Drawing) (d : Chord) :=
  ∃ m, d.1 < m ∧ m < d.2 ∧ (d.1,m) ∈ P ∧ (m,d.2) ∈ P ∧
    ∀ z ∈ P, z ≠ d → encloses d z → encloses (d.1,m) z ∨ encloses (m,d.2) z

lemma inside_lift {d : Chord} {Q : Drawing} (sub : P ⊆ Q)
    (inc : ∀ y ∈ Q, encloses d y → y ∈ P) :
    Terminal P d ∨ Branches P d → Terminal Q d ∨ Branches Q d := by
  rintro (h|⟨m,l,r,x,y,t⟩)
  · exact Or.inl (fun z hz u => h z (inc _ hz u) u)
  exact Or.inr ⟨m,l,r,sub x,sub y,fun z hz n u => t z (inc _ hz u) n u⟩

lemma arity (h : Region cap a b P k) (d : Chord) (hd : d ∈ P) :
    Terminal P d ∨ Branches P d := by
  induction h with
  | border _ =>
    left
    obtain rfl := mem_singleton.mp hd
    exact fun z hz _ => mem_singleton.mp hz
  | @join u v c L R i j l r ok hl hr =>
    have ac := (segment_bounds l).1
    have cb := (segment_bounds r).1
    simp only [mem_insert,mem_union] at hd
    rcases hd with rfl|p|p
    · right
      refine ⟨c,ac,cb,mem_insert_of_mem (mem_union_left _ (last_side l)),
        mem_insert_of_mem (mem_union_right _ (last_side r)),?_⟩
      intro z hz ne _
      rcases mem_insert.mp hz with eq|q
      · exact (ne eq).elim
      rcases mem_union.mp q with q|q
      · obtain ⟨m,_,g,_⟩ := (segment_bounds l).2 _ q
        exact Or.inl ⟨m,g⟩
      obtain ⟨m,_,g,_⟩ := (segment_bounds r).2 _ q
      exact Or.inr ⟨m,g⟩
    · refine inside_lift (fun _ hx => mem_insert_of_mem (mem_union_left _ hx)) ?_ (hl p)
      intro y hy en
      obtain ⟨_,_,_,_⟩ := (segment_bounds l).2 _ p
      rcases mem_insert.mp hy with rfl|g
      · exact False.elim ((show v ≤ c from en.2.trans (by omega)).not_gt cb)
      rcases mem_union.mp g with gy|gy
      · exact gy
      obtain ⟨_,_,_,_⟩ := (segment_bounds r).2 _ gy
      unfold encloses at en
      omega
    refine inside_lift (fun _ hx => mem_insert_of_mem (mem_union_right _ hx)) ?_ (hr p)
    intro y hy en
    obtain ⟨_,_,_,_⟩ := (segment_bounds r).2 _ p
    rcases mem_insert.mp hy with rfl|g
    · exact False.elim ((show c ≤ u from le_trans (by omega) en.1).not_gt ac)
    rcases mem_union.mp g with gy|gy
    · obtain ⟨_,_,_,_⟩ := (segment_bounds l).2 _ gy
      unfold encloses at en
      omega
    exact gy

lemma encloses_antisymm {u v : Chord} (h : encloses u v) (g : encloses v u) : v = u :=
  Prod.ext (le_antisymm g.1 h.1) (le_antisymm h.2 g.2)

lemma is_parent (h : Region cap a b P k) {d x : Side P} (g : parentOf P d = some x) :
    x ≠ d ∧ encloses x.val d.val ∧
    ∀ z ∈ P, z ≠ d.val → encloses z d.val → encloses z x.val := by
  have spec := parent_spec h d
  rw [g] at spec
  obtain ⟨⟨ne,r⟩,f⟩ := spec
  exact ⟨fun eq => ne (eq ▸ rfl),r,fun z hz n p => f z hz ⟨n,p⟩⟩

lemma no_child (h : Region cap a b P k) (d : Side P) (term : Terminal P d.val) (x : Vertex P) :
    linked P (some d) x ↔ x = parentOf P d := by
  constructor
  · rintro ⟨u,⟨eq,rfl⟩|⟨rfl,eq⟩⟩
    · rw [Option.some.inj eq]
    obtain ⟨ne,lo,_⟩ := is_parent h eq.symm
    exact False.elim (ne (Subtype.ext (term _ u.property lo).symm))
  rintro rfl
  exact ⟨d,Or.inl ⟨rfl,rfl⟩⟩

end QuartetBlobProof
