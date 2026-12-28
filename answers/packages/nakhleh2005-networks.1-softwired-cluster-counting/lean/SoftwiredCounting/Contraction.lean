import SoftwiredCounting.Paths

namespace SoftwiredCounting

section Contraction

variable {W L : Type*} [DecidableEq W]

/-- Delete x, replacing every two-arc route through x by one arc. -/
def contractedArc (R : W → W → Prop) (x : W)
    (u v : {w : W // w ≠ x}) : Prop :=
  R u.val v.val ∨ (R u.val x ∧ R x v.val)

/-- A removed unary vertex is represented by its unique retained successor. -/
def collapseVertex (x y : W) (hy : y ≠ x) (u : W) : {w : W // w ≠ x} :=
  if hu : u = x then ⟨y, hy⟩ else ⟨u, hu⟩

@[simp] theorem collapse_kept (x y : W) (hy : y ≠ x) (u : {w : W // w ≠ x}) :
    collapseVertex x y hy u.val = u := by
  apply Subtype.ext
  simp [collapseVertex, u.property]

theorem collapse_step (R : W → W → Prop) (x y : W) (hy : y ≠ x)
    (hxy : R x y) (only : ∀ z, R x z → z = y) {u v : W} (h : R u v) :
    Relation.ReflTransGen (contractedArc R x)
      (collapseVertex x y hy u) (collapseVertex x y hy v) := by
  by_cases hu : u = x
  · subst u
    have hv : v = y := only v h
    subst v
    have hh : collapseVertex x y hy x = collapseVertex x y hy y := by
      simp [collapseVertex, hy]
    rw [hh]
  · by_cases hv : v = x
    · subst v
      have hh : contractedArc R x ⟨u, hu⟩ ⟨y, hy⟩ := Or.inr ⟨h, hxy⟩
      simpa [collapseVertex, hu] using (Relation.ReflTransGen.single hh)
    · have hh : contractedArc R x ⟨u, hu⟩ ⟨v, hv⟩ := Or.inl h
      simpa [collapseVertex, hu, hv] using (Relation.ReflTransGen.single hh)

theorem collapse_path (R : W → W → Prop) (x y : W) (hy : y ≠ x)
    (hxy : R x y) (only : ∀ z, R x z → z = y) {u v : W}
    (h : Relation.ReflTransGen R u v) :
    Relation.ReflTransGen (contractedArc R x)
      (collapseVertex x y hy u) (collapseVertex x y hy v) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.trans (collapse_step R x y hy hxy only hstep)

theorem lift_contracted_path (R : W → W → Prop) (x : W)
    {u v : {w : W // w ≠ x}}
    (h : Relation.ReflTransGen (contractedArc R x) u v) :
    Relation.ReflTransGen R u.val v.val := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
      rcases hstep with hdirect | ⟨hfirst, hsecond⟩
      · exact ih.tail hdirect
      · exact (ih.tail hfirst).tail hsecond

/-- Both directions are proved, including when the old starting vertex is deleted. -/
theorem collapse_reaches_iff (R : W → W → Prop) (leaf : L → W) (x y : W)
    (hy : y ≠ x) (hxy : R x y) (only : ∀ z, R x z → z = y)
    (leaf_kept : ∀ l, leaf l ≠ x) (u : W) (l : L) :
    Relation.ReflTransGen R u (leaf l) ↔
      Relation.ReflTransGen (contractedArc R x)
        (collapseVertex x y hy u) ⟨leaf l, leaf_kept l⟩ := by
  constructor
  · intro h
    have hc := collapse_path R x y hy hxy only h
    simpa [collapseVertex, leaf_kept l] using hc
  · intro h
    have hl := lift_contracted_path R x h
    by_cases hu : u = x
    · subst u
      have hp : Relation.ReflTransGen R y (leaf l) := by
        simpa [collapseVertex] using hl
      exact (Relation.ReflTransGen.single hxy).trans hp
    · simpa [collapseVertex, hu] using hl

/-- Suppression preserves the entire family, not just the descendants at retained vertices. -/
theorem contraction_preserves_cluster_family (R : W → W → Prop) (leaf : L → W)
    (x y : W) (hy : y ≠ x) (hxy : R x y) (only : ∀ z, R x z → z = y)
    (leaf_kept : ∀ l, leaf l ≠ x) (C : Set L) :
    (∃ u : W, C = {l | Relation.ReflTransGen R u (leaf l)}) ↔
      (∃ u : {w : W // w ≠ x},
        C = {l | Relation.ReflTransGen (contractedArc R x) u ⟨leaf l, leaf_kept l⟩}) := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨collapseVertex x y hy u, ?_⟩
    ext l
    exact collapse_reaches_iff R leaf x y hy hxy only leaf_kept u l
  · rintro ⟨u, rfl⟩
    refine ⟨u.val, ?_⟩
    ext l
    simpa only [Set.mem_setOf_eq, collapse_kept] using
      (collapse_reaches_iff R leaf x y hy hxy only leaf_kept u.val l).symm

end Contraction

end SoftwiredCounting
