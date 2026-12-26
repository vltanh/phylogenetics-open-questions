module

public import SmallDuplication.Ports

@[expose] public noncomputable section

namespace SmallDuplication
open scoped Classical
variable {v n : ℕ} {G : GeneTree v n} {a b x y u p q z : Fin v}

variable {e : Edge G}

lemma IsBinaryTree.facing (g : IsBinaryTree G) (e : Edge G) (u : Fin v) :
    ∃! p, FacesRoot e u p := by
  by_cases h : u = e.val.1
  · subst u
    exact ⟨e.val.2,⟨e.property,by simp⟩,fun p z => by simpa using z.2⟩
  · obtain ⟨p,k,i⟩ := g.port h
    exact ⟨p,⟨k,by simpa [h]⟩,fun q z =>
      g.port_unique z.1 k (by simpa [h] using z.2) i⟩

lemma parent_side
    (h : FacesRoot e u p) : u = e.val.1 ∨ Side G p u e.val.1 := by
  by_cases d : u = e.val.1
  · exact .inl d
  · exact .inr (by simpa [d] using h.2)

lemma IsBinaryTree.cone (g : IsBinaryTree G) (h : FacesRoot e u p) :
    Ancestor e (some u) (some x) ↔ Side G u p x := by
  constructor
  · rintro (h'|eq|⟨u',x',a,l,k,w,d,r⟩)
    · contradiction
    · cases eq; exact side_self _ _ _
    · cases l; cases k
      exact g.inner h.1 w (by rintro rfl; exact d h) r
  · intro hx
    by_cases d : u = x
    · exact .inr (.inl (congrArg some d))
    obtain ⟨a,k,t,z⟩ := g.split h.1 hx d
    exact .inr (.inr ⟨u,x,a,rfl,rfl,k,fun i => t ((g.facing e u).unique h i),z⟩)

lemma IsBinaryTree.above (g : IsBinaryTree G)
    (h : FacesRoot e u p) (k : FacesRoot e x q) (d : u ≠ x)
    (z : Side G u p x) : Side G q x u := by
  have hx : x ≠ e.val.1 := by
    intro he
    rcases parent_side h with s|s
    · exact d (s.trans he.symm)
    · exact g.excl h.1 z (he.symm ▸ s)
  obtain ⟨w,m,b⟩ := g.port d.symm
  have wto : Side G w x e.val.1 := by
    rcases parent_side h with s|s
    · rw [← s]; exact b
    have np : x ≠ p := by rintro rfl; exact g.away h.1 z
    have bw : Side G w x p := b.step h.1 (by grind)
    exact g.nested (g.rev h.1) m z bw s
  have eq := g.port_unique k.1 m ((parent_side k).resolve_left hx) wto
  rw [eq]
  exact b

def coneSet (e : Edge G) (a : Option (Fin v)) : Finset (Fin v) :=
  Finset.univ.filter fun x => Ancestor e a (some x)

@[simp] lemma mem_coneSet {u : Option (Fin v)} :
    x ∈ coneSet e u ↔ Ancestor e u (some x) := by simp [coneSet]

lemma self_cone (e : Edge G) (x : Fin v) : x ∈ coneSet e (some x) :=
  mem_coneSet.mpr (.inr (.inl rfl))

lemma root_cone (e : Edge G) (x : Fin v) : x ∈ coneSet e none :=
  mem_coneSet.mpr (.inl rfl)

variable {i j : Option (Fin v)}

lemma IsBinaryTree.contains (g : IsBinaryTree G) :
    Ancestor e i j ↔ coneSet e j ⊆ coneSet e i := by
  cases i with
  | none => exact ⟨fun _ x _ => root_cone e x,fun _ => .inl rfl⟩
  | some a =>
    obtain ⟨p,h,_⟩ := g.facing e a
    cases j with
    | none =>
      constructor
      · simp [Ancestor]
      · intro sub
        exact (g.away h.1 ((g.cone h).mp (mem_coneSet.mp (sub (root_cone _ p))))).elim
    | some b =>
      refine ⟨fun t => ?_, fun sub => mem_coneSet.mp (sub (self_cone _ b))⟩
      by_cases d : a = b
      · rw [d]
      obtain ⟨q,k,_⟩ := g.facing e b
      have b' := (g.cone h).mp t
      have a' := g.above h k d b'
      have pa := g.ne h.1
      have np : b ≠ p := by rintro rfl; exact g.away h.1 b'
      have pq : Side G q b p := a'.step h.1 (by grind)
      intro x hx
      rw [mem_coneSet,g.cone k] at hx
      rw [mem_coneSet,g.cone h]
      exact g.nested k.1 (g.rev h.1) pq b' hx

lemma IsBinaryTree.compare (g : IsBinaryTree G)
    (h : Ancestor e i (some x)) (k : Ancestor e j (some x)) :
    Ancestor e i j ∨ Ancestor e j i := by
  cases i with
  | none => exact Or.inl (.inl rfl)
  | some a =>
    cases j with
    | none => exact Or.inr (.inl rfl)
    | some b =>
      obtain ⟨p,l,_⟩ := g.facing e a
      obtain ⟨q,r,_⟩ := g.facing e b
      simp only [g.cone l, g.cone r] at *
      by_contra! d
      exact g.excl r.1 k (g.nested l.1 r.1 (g.flip l.1 d.1) (g.flip r.1 d.2) h)

lemma IsBinaryTree.anti (g : IsBinaryTree G)
    (h : Ancestor e i j) (k : Ancestor e j i) : i = j := by
  cases i with
  | none => cases j <;> simp_all [Ancestor]
  | some a =>
    cases j with
    | none => simp [Ancestor] at h
    | some b =>
      obtain ⟨p,l,_⟩ := g.facing e a
      obtain ⟨q,r,_⟩ := g.facing e b
      by_cases d : a = b
      · rw [d]
      exact (g.excl r.1 ((g.cone r).mp k) (g.above l r d ((g.cone l).mp h))).elim

end SmallDuplication
