module

public import LevelOneCover.Matches

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H : Network} {x y z u v w a b : ℕ} {e : Arc}

lemma strict_of_ne {r : ℕ → ℕ → Prop} (p : ReflTransGen r x y) (ne : x ≠ y) :
    TransGen r x y := by
  rcases p.cases_head with f|⟨u,h,k⟩
  · exact (ne f).elim
  exact (TransGen.single h).trans_left k

lemma Clean.no_back (h : N.Clean) (f : N.E x y) : ¬N.Reaches y x :=
  fun p => h.acyc _ (f.path.trans_left p)

lemma Clean.no_root_path (h : N.Clean) (f : N.E x y) : ¬N.Reaches y N.root := by
  intro p
  rcases p.cases_tail with eq|⟨_,_,he⟩
  · exact h.root _ (eq.symm ▸ f)
  exact h.root _ he

abbrev UPath (A : Finset Arc) := ReflTransGen (undirected A)

lemma UPath.rev {A : Finset Arc} (p : UPath A u v) : UPath A v u := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact .head (Or.symm e) ih

lemma avoid_left (p : N.Reaches a b) (hn : ¬N.Reaches y b) :
    UPath (N.arcs.erase (x,y)) a b := by
  induction p with
  | refl => exact .refl
  | @tail u v _ e ih =>
    exact (ih (fun q => hn (q.tail e))).tail (Or.inl (mem_erase.mpr
      ⟨fun eq => hn (by rw [show v = y from congrArg Prod.snd eq]),e⟩))

lemma avoid_right (p : N.Reaches a b) (hn : ¬N.Reaches a x) :
    UPath (N.arcs.erase (x,y)) a b := by
  induction p with
  | refl => exact .refl
  | @tail u v q e ih =>
    exact ih.tail (Or.inl (mem_erase.mpr
      ⟨fun eq => hn (by rw [← show u = x from congrArg Prod.fst eq];exact q),e⟩))

def Gateway (N : Network) (x y : ℕ) : Prop :=
  ∀ ⦃u v⦄, N.E u v → ¬N.Reaches y u → N.Reaches y v → (u,v) = (x,y)

lemma Rooted.gateway (h : N.Rooted) (e : N.E x y) : Bridge N (x,y) ↔ N.Gateway x y := by
  constructor
  · intro hb u v f hu hv
    by_contra he
    have r := (avoid_left (x := x) (h.conn _ e.left) (h.toClean.no_back e)).rev
    have s := avoid_left (x := x) (h.conn _ f.left) hu
    have t := (avoid_right (y := y) hv (h.toClean.no_back e)).rev
    exact hb.2 (strict_of_ne (((r.trans s).tail (Or.inl (mem_erase.mpr ⟨he,f⟩))).trans t)
      (h.toClean.ne e))
  intro hg
  refine ⟨e,?_⟩
  have closed {u v} (p : UPath (N.arcs.erase (x,y)) u v) (hu : N.Reaches y u) :
      N.Reaches y v := by
    induction p with
    | refl => exact hu
    | tail _ f ih =>
      rcases f with f|f
      · exact ih.tail (mem_erase.mp f).2
      by_contra hn
      exact (mem_erase.mp f).1 (hg (mem_erase.mp f).2 hn ih)
  intro p
  exact h.toClean.no_back e (closed (UPath.rev p.to_reflTransGen) .refl)

lemma bridge_iff (h : N.Binary) (e : N.E x y) : Bridge N (x,y) ↔ N.Gateway x y := h.rooted.gateway e

lemma gateway_single (hc : N.Clean) (hg : N.Gateway x y) (e : N.E x y) :
    N.parents y = {x} := by
  apply parents_unique.mpr
  intro u
  exact ⟨fun f => congrArg Prod.fst (hg f (hc.no_back f) .refl),fun eq => eq.symm ▸ e⟩

lemma single_bridge (h : N.Binary) (e : N.E x y)
    (hs : ∀ u, N.Reaches y u → N.inDegree u = 1) : Bridge N (x,y) := by
  apply (bridge_iff h e).mpr
  intro u v f hu hv
  have h₁ := hs v hv
  rcases hv.cases_tail with eq|⟨w,hw,hf⟩
  · subst v
    exact Prod.ext ((parents_unique.mp (parent_of_one h₁ e) u).mp f) rfl
  have eq := (parents_unique.mp (parent_of_one h₁ hf) u).mp f
  exact (hu (eq.symm ▸ hw)).elim

lemma leaf_bridge (h : N.Binary) (e : N.E x y) (l : y ∈ N.leaves) : Bridge N (x,y) := by
  apply single_bridge h e
  intro z hz
  rcases hz.cases_head with eq|⟨w,hw,_⟩
  · subst z
    exact h.one_leaf_parent l (fun he => h.clean.root _ (he ▸ e))
  exact (outdeg_zero.mp (mem_leaf.mp l).2 _ hw).elim

lemma mem_cycle : e ∈ cycleArcs N ↔ e ∈ N.arcs ∧ ¬Bridge N e := mem_filter

lemma ret_cycle (h : N.Binary) (e : N.E x y) (r : y ∈ N.reticulations) :
    (x,y) ∈ cycleArcs N := by
  refine mem_cycle.mpr ⟨e,fun g => ?_⟩
  have hs := in_one.mpr ⟨_,gateway_single h.clean ((bridge_iff h e).mp g) e⟩
  exact (by have := (mem_ret.mp r).2;omega : False)

end
end Network
end LevelOneCover
