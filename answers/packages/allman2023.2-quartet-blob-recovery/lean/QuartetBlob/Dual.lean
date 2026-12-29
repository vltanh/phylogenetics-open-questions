module

public import QuartetBlob.Laminar

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

variable {cap a b k : ℕ} {P : Drawing}

lemma branch_ok (h : Region cap a b P k) (e d : Side P) (ne : d ≠ e) :
    under e (some d) ↔ under e (parentOf P d) := by
  have f := parent_spec h d
  have diff : e.val ≠ d.val := fun eq => ne (Subtype.ext eq.symm)
  cases g : parentOf P d with
  | none =>
    rw [g] at f
    exact iff_of_false (fun u => f e.val e.property ⟨diff,u⟩) id
  | some x =>
    rw [g] at f
    obtain ⟨⟨_,m⟩,t⟩ := f
    refine ⟨fun u => t e.val e.property ⟨diff,u⟩,?_⟩
    exact fun u => ⟨u.1.trans m.1,m.2.trans u.2⟩

lemma branch_step (h : Region cap a b P k) (e : Side P) (u v : Vertex P)
    (near : afterCut P e u v) : under e u ↔ under e v := by
  obtain ⟨d,ne,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := near
  · exact branch_ok h e d ne
  exact (branch_ok h e d ne).symm

def remaining (b : ℕ) (d : Side P) := d.val.1 + b - d.val.2

lemma climb (h : Region cap a b P k) (d x : Side P) (eq : parentOf P d = some x) :
    remaining b x < remaining b d := by
  have f := parent_spec h d
  rw [eq] at f
  obtain ⟨⟨ne,m⟩,_⟩ := f
  have := ((segment_bounds h).2 _ x.property).2.2.1
  have := ((segment_bounds h).2 _ d.property).2.2.1
  rw [Ne,Prod.ext_iff] at ne
  unfold remaining
  unfold encloses at m
  omega

lemma outside_root (h : Region cap a b P k) (e d : Side P)
    (out : ¬ under e (some d)) : rootSide P e (some d) := by
  suffices ∀ l, ∀ w : Side P, remaining b w = l →
      ¬ under e (some w) → rootSide P e (some w) from this _ d rfl out
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro w rank no
    have ne : w ≠ e := by rintro rfl; exact no ⟨le_rfl,le_rfl⟩
    have u : ¬under e (parentOf P w) := fun g => no ((branch_ok h e w ne).mpr g)
    have up : rootSide P e (parentOf P w) := by
      cases g : parentOf P w with
      | none => exact Relation.ReflTransGen.refl
      | some x =>
        have lt := climb h w x g
        rw [g] at u
        exact ih _ (rank ▸ lt) x rfl u
    exact Relation.ReflTransGen.tail up ⟨w,ne,Or.inr ⟨rfl,rfl⟩⟩

lemma split_descendants (h : Region cap a b P k) (e : Side P) (v : Vertex P) :
    rootSide P e v ↔ ¬ under e v := by
  constructor
  · intro g
    induction g with
    | refl => exact id
    | tail u s ih => exact fun t => ih ((branch_step h e _ _ s).mpr t)
  intro p
  cases v with
  | none => exact Relation.ReflTransGen.refl
  | some d => exact outside_root h e d p

theorem dual_cut (p : Polygon n P k) (e : Side P) (w : Switch) (x : Gap n) :
    rootSide P e (leafAt P w x) ↔ ¬coversCopy w e.val x := by
  obtain ⟨_,_,r⟩ := p
  rw [split_descendants r,under_leaf r]

theorem quartet_by_cuts (p : Polygon n P k) (w : Switch) (x y z t : Gap n) :
    treeQuartet P w x y z t ↔ copyQuartet P w x y z t := by
  classical
  simp only [treeQuartet,dual_cut p,not_not,copyQuartet]
  exact ⟨by rintro ⟨⟨d,h⟩,v⟩; exact ⟨d,h,v⟩,by rintro ⟨d,h,v⟩; exact ⟨⟨d,h⟩,v⟩⟩

end QuartetBlobProof
