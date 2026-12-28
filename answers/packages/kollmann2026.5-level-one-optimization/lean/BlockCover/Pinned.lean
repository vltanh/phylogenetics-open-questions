module

public import BlockCover.Locks

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network
namespace Network

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A Y Z K : Finset ℕ} {p q : Pair} {e : Arc} {S I O : List Pair}

lemma two_noop (h : T.leaves = {x,y}) (a : (x,y) ∉ S) (b : (y,x) ∉ S) :
    T.reduce S = T := by
  induction S with
  | nil => rfl
  | cons p S ih =>
    rw [List.mem_cons,not_or] at a b
    rw [reduce_cons,pick_noop,ih a.2 b.2]
    rcases p with ⟨u,v⟩
    simp only [h,mem_insert,mem_singleton]
    grind

lemma Tree.pinned (t : N.Tree) (c : {x,y} ∈ N.deck N.leaves)
    (n : x ≠ y) (z : a ≠ y) (m : MinimalReduction N S)
    (avoid : ∀ p ∈ S, p.2 ≠ x) : (x,a) ∉ S := by
  induction S generalizing N with
  | nil => simp
  | cons p S ih =>
    obtain ⟨_,k⟩ := m.first
    have u := (t.changes p).mp k.changes
    have ex := avoid p List.mem_cons_self
    have share (b) (i : b ∈ ({p.1,p.2} : Finset ℕ)) (j : b ∈ ({x,y} : Finset ℕ)) :
        p.1 = x ∧ p.2 = y := by
      have q := t.one.laminar N.leaf_nodes u.2 c i j
      have e := u.1
      simp only [insert_subset_iff,singleton_subset_iff,mem_insert,mem_singleton] at q
      grind
    have same : p.1 = x → p.2 = y :=
      fun e => (share x (by simp [e]) (by simp)).2
    rw [List.mem_cons,not_or]
    refine ⟨fun e => z (by rw [← show p.2 = a from (congrArg Prod.snd e).symm,
      same (congrArg Prod.fst e.symm)]),?_⟩
    by_cases q : p.1 = x
    · exact fun v => (t.drop k) (q.symm ▸ ((m.tail t.1).label v).2.1)
    have q' : p.2 ≠ y := fun e => q (share y (by simp [e]) (by simp)).1
    have j : p.1 ≠ y := fun e => q (share y (by simp [e]) (by simp)).1
    have f := (t.changes (x,y)).mpr ⟨n,c⟩
    have g := (t.after (p := p) (q := (x,y)) ⟨q,j,ex,q'⟩).mpr f
    exact ih (t.pick p) (((t.pick p).changes (x,y)).mp g).2 (m.tail t.1)
      (fun _ hp => avoid _ (List.mem_cons_of_mem _ hp))

namespace Gall
variable (g : N.Gall r)
include g

lemma retained (e : N.E u r) (n : v ≠ u)
    (k : N.PickAt (x,y) (v,r)) :
    {x,y} ∈ N.hierarchy (N.trim (u,r)).arcs N.leaves := by
  have a : x ∈ N.leaves := k.first
  have b : y ∈ N.leaves := k.second
  obtain ⟨_,fx,fy,fr⟩ := g.first k
  change N.E v r at fr
  change N.E r x at fx
  change N.E v y at fy
  have e₁ : (N.trim (u,r)).E v r := trim_edge.mpr ⟨fun t => n t.1,fr⟩
  have e₂ : (N.trim (u,r)).E v y := trim_edge.mpr ⟨fun t => n t.1,fy⟩
  have e₃ : (N.trim (u,r)).E r x := trim_edge.mpr ⟨fun t => (g.binary.clean.ne e) t.1.symm,fx⟩
  rw [hierarchy,mem_erase,mem_image]
  refine ⟨by simp,v,fr.left,?_⟩
  ext z
  rw [mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hz,p⟩
    have sub : N.Reaches v z := ReflTransGen.mono (show
        (N.trim (u,r)).E ≤ N.E from fun _ _ t => (trim_edge.mp t).2) _ _ p
    rcases descendant_pair g.binary fr fy (fun q => g.hybrid_open (q.symm ▸ b)) hz sub with p|p
    · exact Or.inl (g.descend fx p hz)
    exact Or.inr (leaf_stop b p).symm
  rintro (rfl|rfl)
  · exact ⟨a,e₁.desc.trans e₃.desc⟩
  exact ⟨b,e₂.desc⟩


end Gall
end Network
end
end BlockCover
