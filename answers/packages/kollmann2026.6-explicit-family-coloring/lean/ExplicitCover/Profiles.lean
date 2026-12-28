module

public import ExplicitCover.Directions
public import ExplicitCover.Restriction

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

variable {T U V W : Tree} {p q : Pick} {A X Y : Finset ℕ} {x y z : ℕ}
    {S L R : List Pick} {b d : Bool}

def Matches (T : Tree) (S : List Pick) (o : Orientation) :=
  ∀ A : Finset ℕ, T.leaves ∩ A ≠ ∅ → ∀ b, Covers T S A b ↔ Extends o (T.profile A b)

lemma matches_tip (x : ℕ) (o : Orientation) : Matches (tip x) [] o := by
  intro A h b
  have n : x ∈ A := by simpa [Finset.ext_iff] using h
  simp [Covers,Tree.restrict,n,Extends,profile,profileFrom]

lemma Schedule.matches {o : Orientation} (m : Schedule U V S L R x y (o []))
    (h : Disjoint U.leaves V.leaves) (l : Matches U L (shift [false] o))
    (r : Matches V R (shift [true] o)) : Matches (fork U V) S o := by
  intro A ha b
  by_cases u : U.leaves ∩ A = ∅
  · have v : V.leaves ∩ A ≠ ∅ := by
      rw [fork_leaves,union_inter_distrib_right,u,empty_union] at ha
      exact ha
    rw [m.right_only h u v,extends_right u,r _ v]
  by_cases v : V.leaves ∩ A = ∅
  · rw [m.left_only h u v,extends_left u v,l _ u]
  rw [m.both h u v,extends_both u v,l _ u,r _ v]

lemma canonical_matches (T : Tree) (ht : T.labels.Nodup) (o : Orientation) :
    Effective T (T.canonical o) ∧ T.reduce (T.canonical o) = tip (lastLeaf T o) ∧
      Matches T (T.canonical o) o := by
  induction T generalizing o with
  | tip x => exact ⟨trivial,rfl,matches_tip _ _⟩
  | fork U V l r =>
    obtain ⟨a,b,d⟩ := nodup.mp ht
    obtain ⟨hl,x,lm⟩ := l a (shift [false] o)
    obtain ⟨hr,y,rm⟩ := r b (shift [true] o)
    obtain ⟨s,t⟩ := canonical_rule U V o
    rw [s,t]
    have m : Schedule U V _ _ _ _ _ (o []) := ⟨hl,x,hr,y,Weave.append _ _ _⟩
    exact ⟨(m.full d).1,(m.full d).2,m.matches d lm rm⟩

lemma minimal_matches (T : Tree) (ht : T.labels.Nodup) (m : Minimal T S) :
    ∃ o : Orientation, Matches T S o := by
  induction T generalizing S with
  | tip x =>
    obtain rfl := tip_effective m.1
    exact ⟨fun _ => false,matches_tip _ _⟩
  | fork U V l r =>
    obtain ⟨L,R,x,y,d,z⟩ := decompose ht m
    obtain ⟨a,b,h⟩ := nodup.mp ht
    obtain ⟨o,f⟩ := l a (S := L) ⟨z.left,x,z.xmem⟩
    obtain ⟨q,g⟩ := r b (S := R) ⟨z.right,y,z.ymem⟩
    exact ⟨branch d o q,z.matches (o := branch d o q) h f g⟩

/-- `lem:canonical` Postorder realizes each orientation and its requested subtrees. -/
theorem Proof.canonical_profile (T : Tree) (ht : T.labels.Nodup) (o : Orientation) :
    Minimal T (T.canonical o) ∧
    ∀ A : Finset ℕ, Target T A → ∀ survival : Bool,
      Covers T (T.canonical o) A survival ↔ Extends o (T.profile A survival) := by
  obtain ⟨a,b,c⟩ := canonical_matches T ht o
  exact ⟨⟨a,_,b⟩,fun A m => c A m.active⟩

/-- `lem:profile` An arbitrary interleaving determines the same kind of profile. -/
theorem Proof.minimal_profile (T : Tree) (ht : T.labels.Nodup) (S : List Pick)
    (hs : Minimal T S) :
    ∃ o : Orientation, ∀ A : Finset ℕ, Target T A → ∀ survival : Bool,
      Covers T S A survival ↔ Extends o (T.profile A survival) := by
  obtain ⟨o,h⟩ := minimal_matches T ht hs
  exact ⟨o,fun A m => h A m.active⟩

end ExplicitCover
