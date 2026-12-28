module

public import QuartetBlob.Arity

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

variable {cap a b k : ℕ} {P : Drawing}

lemma direct_parent (h : Region cap a b P k) (u d : Side P) (ne : d.val ≠ u.val)
    (cover : encloses d.val u.val)
    (rule : ∀ y ∈ P, y ≠ d.val → encloses d.val y → encloses y u.val → y = u.val) :
    parentOf P u = some d := by
  have spec := parent_spec h u
  cases e : parentOf P u with
  | none =>
    rw [e] at spec
    exact (spec _ d.property ⟨ne,cover⟩).elim
  | some y =>
    obtain ⟨n,p,z⟩ := is_parent h e
    have eq : y.val = d.val := by
      by_contra w
      exact n (Subtype.ext (rule _ y.property w (z _ d.property ne cover) p))
    exact congrArg some (Subtype.ext eq)

lemma siblings (h : Region cap a b P k) (d l r : Side P)
    (t : ∀ y ∈ P, y ≠ d.val → encloses d.val y → encloses l.val y ∨ encloses r.val y)
    (fl : encloses d.val l.val) (fr : encloses d.val r.val)
    (lr : l.val.2 ≤ r.val.1) :
    parentOf P l = some d ∧ parentOf P r = some d ∧
    ∀ x, linked P (some d) x ↔ x = parentOf P d ∨ x = some l ∨ x = some r := by
  have lt := ((segment_bounds h).2 _ l.property).2.1
  have rt := ((segment_bounds h).2 _ r.property).2.1
  have dl : d.val ≠ l.val := by unfold encloses at fl fr; rw [Ne,Prod.ext_iff]; omega
  have dr : d.val ≠ r.val := by unfold encloses at fl fr; rw [Ne,Prod.ext_iff]; omega
  have left : parentOf P l = some d := by
    refine direct_parent h l d dl fl ?_
    intro y hy u p q
    rcases t _ hy u p with s|s
    · exact encloses_antisymm s q
    unfold encloses at s q
    omega
  have right : parentOf P r = some d := by
    refine direct_parent h r d dr fr ?_
    intro y hy u p q
    rcases t _ hy u p with s|s
    · unfold encloses at s q
      omega
    exact encloses_antisymm s q
  refine ⟨left,right,?_⟩
  intro x
  constructor
  · rintro ⟨u,⟨eq,rfl⟩|⟨rfl,eq⟩⟩
    · exact Or.inl (by rw [Option.some.inj eq])
    obtain ⟨n,p,v⟩ := is_parent h eq.symm
    rcases t _ u.property (fun f => n (Subtype.ext f.symm)) p with s|s
    · have e : l.val = u.val := by
        by_contra e
        exact dl (encloses_antisymm fl (v _ l.property e s)).symm
      exact Or.inr (Or.inl (congrArg some (Subtype.ext e.symm)))
    have e : r.val = u.val := by
      by_contra e
      exact dr (encloses_antisymm fr (v _ r.property e s)).symm
    exact Or.inr (Or.inr (congrArg some (Subtype.ext e.symm)))
  rintro (rfl|rfl|rfl)
  · exact ⟨d,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨l,Or.inr ⟨rfl,left.symm⟩⟩
  exact ⟨r,Or.inr ⟨rfl,right.symm⟩⟩

lemma first_endpoint (h : Region cap a b P k) :
    ∃ u, ∀ x, linked P none x ↔ x = u := by
  let d : Side P := ⟨(a,b),last_side h⟩
  have top (u : Side P) : encloses d.val u.val := by
    obtain ⟨lo,_,hi,_⟩ := (segment_bounds h).2 _ u.property
    exact ⟨lo,hi⟩
  have root : parentOf P d = none := by
    cases e : parentOf P d with
    | none => rfl
    | some g =>
      obtain ⟨ne,p,_⟩ := is_parent h e
      exact (ne (Subtype.ext (encloses_antisymm (top g) p))).elim
  refine ⟨some d,?_⟩
  intro x
  constructor
  · rintro ⟨u,⟨bad,_⟩|⟨rfl,eq⟩⟩
    · contradiction
    have g := parent_spec h u
    rw [← eq] at g
    have val : d.val = u.val := by
      by_contra n
      exact g _ d.property ⟨n,top _⟩
    exact congrArg _ (Subtype.ext val.symm)
  rintro rfl
  exact ⟨d,Or.inr ⟨rfl,root.symm⟩⟩

lemma internal (p : Region cap a b P k) (d : Side P) (branch : Branches P d.val) :
    ∃ u v z, u ≠ v ∧ v ≠ z ∧ u ≠ z ∧
      ∀ x, linked P (some d) x ↔ x = u ∨ x = v ∨ x = z := by
  obtain ⟨m,lo,hi,l,r,t⟩ := branch
  let i : Side P := ⟨(d.val.1,m),l⟩
  let j : Side P := ⟨(m,d.val.2),r⟩
  have f : encloses d.val i.val := ⟨le_rfl,hi.le⟩
  have g : encloses d.val j.val := ⟨lo.le,le_rfl⟩
  obtain ⟨_,_,w⟩ := siblings p d i j t f g le_rfl
  refine ⟨parentOf P d,some i,some j,?_,?_,?_,w⟩
  · intro eq
    exact above_self p d (by rw [eq]; exact f)
  · intro eq
    have := congrArg (fun u : Side P => u.val.1) (Option.some.inj eq)
    exact lo.ne this
  intro eq
  exact above_self p d (by rw [eq]; exact g)

theorem binary_dual (h : Polygon n P k) (v : Vertex P) :
    (∃ u, ∀ x, linked P v x ↔ x = u) ∨
    (∃ u w z, u ≠ w ∧ w ≠ z ∧ u ≠ z ∧
      ∀ x, linked P v x ↔ x = u ∨ x = w ∨ x = z) := by
  obtain ⟨_,_,p⟩ := h
  cases v with
  | none => exact Or.inl (first_endpoint p)
  | some d =>
    rcases arity p d.val d.property with t|t
    · exact Or.inl ⟨_,no_child p d t⟩
    exact Or.inr (internal p d t)

theorem leaf_labels (h : Polygon n P k) (w : Switch) (x : Gap n) :
    ∃ u, ∀ y, linked P (leafAt P w x) y ↔ y = u := by
  obtain ⟨_,_,p⟩ := h
  have f := leaf_spec p w x
  cases e : leafAt P w x with
  | none => exact first_endpoint p
  | some d =>
    rcases arity p d.val d.property with t|t
    · exact ⟨_,no_child p d t⟩
    rw [e] at f
    obtain ⟨m,lo,hi,l,r,_⟩ := t
    obtain ⟨⟨low,up⟩,g⟩ := f
    by_cases h' : copyAt w x < m
    · exact False.elim (hi.not_ge (g _ l ⟨low,h'⟩).2)
    exact False.elim (lo.not_ge (g _ r ⟨not_lt.mp h',up⟩).1)

end QuartetBlobProof
