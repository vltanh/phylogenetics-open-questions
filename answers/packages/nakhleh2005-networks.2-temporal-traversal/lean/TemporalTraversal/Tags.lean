module

public import TemporalTraversal.Parent

set_option autoImplicit false

@[expose] public section

namespace TemporalTraversal
open Finset Relation

variable {X : Type} [DecidableEq X] {A B C D : Family X} {e f : Event}
    {a b c d u v : Cluster X} {l t w z : List (Cluster X)} {k n m : ℕ}
    {s r q : List (Family X)}

variable {x y : X}

def Tag (x : X) (a : Cluster X) (A : Family X) : Prop :=
  a ∈ A ∧ x ∈ a ∧ ∀ z ∈ A, x ∈ z → z = a

def Match (x y : X) (A : Family X) : Prop := ∀ z ∈ A, x ∈ z ↔ y ∈ z

omit [DecidableEq X] in
lemma Tag.read (h : Tag x a A) (m : b ∈ A) : x ∈ b ↔ b = a :=
  ⟨h.2.2 b m,fun e => e.symm ▸ h.2.1⟩

omit [DecidableEq X] in
lemma Tag.same (h : Tag x a A) (g : Tag y a A) : Match x y A :=
  fun _ m => (h.read m).trans (g.read m).symm

lemma Match.ret (h : Match x y A) (g : Step .reticulation A B) : Match x y B := by
  obtain ⟨p,i,q,j,r,l,_,_,_,rfl⟩ := g
  intro z m
  simp only [mem_insert,mem_erase] at m
  rcases m with rfl|rfl|⟨_,_,_,t⟩
  · simp only [mem_union,h _ j,h _ l]
  · simp only [mem_union,h _ i,h _ j]
  exact h _ t

lemma Tag.detect (h : Tag x a A) (g : Tag y b A) (step : Step .reticulation A B)
    (matchB : Match x y B) : a = b := by
  obtain ⟨p,i,q,j,r,l,ne,t,z,rfl⟩ := step
  have f := matchB (p ∪ q) (by simp)
  have u := matchB (q ∪ r) (by simp)
  simp only [mem_union,h.read i,h.read j,h.read l,g.read i,g.read j,g.read l] at f u
  by_cases e : a = p ∨ a = q ∨ a = r
  · grind
  have s := matchB a (by simp [h.1];grind)
  exact g.2.2 _ h.1 (s.mp h.2.1)

def joined (a b : Cluster X) (A : Family X) : Family X :=
  insert (a ∪ b) ((A.erase a).erase b)

def rep (a b c : Cluster X) := if c = a ∨ c = b then a ∪ b else c

lemma Tag.merge (h : Tag x c A) (i : a ∈ A) (j : b ∈ A) :
    Tag x (rep a b c) (joined a b A) := by
  unfold Tag joined rep
  have hz := h.1
  have hx := h.2.1
  have q := h.2.2
  simp only [mem_insert,mem_erase]
  split <;> grind

lemma rep_equal (h : Private A) (i : a ∈ A) (j : b ∈ A) (l : c ∈ A) (m : d ∈ A)
    (ab : a ≠ b) (cd : c ≠ d) (eq : rep a b c = rep a b d) :
    joined c d A = joined a b A := by
  have fresh := (minimal h (Subset.refl A)).fused i j ab
  have q : (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
    unfold rep at eq
    split_ifs at eq <;> grind
  rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  unfold joined
  rw [union_comm,erase_right_comm]

namespace Proof

/-- The intermediate family at a tree followed by a reticulation (`thm:profile`). -/
theorem tree_reticulation_boundary {X : Type} [DecidableEq X] (A B B' C : Family X)
    (hA : Private A) (h₁ : Step .tree A B) (h₂ : Step .reticulation B C)
    (h₁' : Step .tree A B') (h₂' : Step .reticulation B' C) :
    B = B' := by
  obtain ⟨c,l,d,m,cd,rfl⟩ := h₁
  obtain ⟨a,i,b,j,ab,rfl⟩ := h₁'
  obtain ⟨x,hx,u⟩ := hA c l
  obtain ⟨y,hy,v⟩ := hA d m
  have f : Tag x c A := ⟨l,hx,u⟩
  have g : Tag y d A := ⟨m,hy,v⟩
  have p := f.merge l m
  have q := g.merge l m
  simp [rep] at p q
  have w := (p.same q).ret h₂
  exact rep_equal hA i j l m ab cd ((f.merge i j).detect (g.merge i j) h₂' w)

end Proof
end TemporalTraversal
