module

public import ReticulateTargets.Strip

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H P T : Network} {x y z u v w a b r : ℕ}


lemma walk_image {A D : Finset Arc} (π : ℕ → ℕ)
    (f : ∀ a b, (a,b) ∈ A → π a = π b ∨ (π a,π b) ∈ D)
    (p : UPath A x y) : UPath D (π x) (π y) := by
  induction p with
  | refl => exact .refl
  | tail _ e ih =>
    rcases e with e|e
    · rcases f _ _ e with eq|q
      · rwa [←eq]
      exact ih.tail (.inl q)
    rcases f _ _ e with eq|q
    · rwa [eq]
    exact ih.tail (.inr q)

def collapse (v y r a : ℕ) := if a = v ∨ a = y then r else a

namespace Sprout
variable (h : N.Sprout v y r)
include h

lemma remains (e : N.E a b) (av : a ≠ v) :
    collapse v y r a = a ∧ b ≠ y ∧ collapse v y r b = remap v r b ∧
    (N.strip v y r).E a (remap v r b) := by
  have ay : a ≠ y := fun t => e.not_leaf (t.symm ▸ h.leaf)
  have by' : b ≠ y := fun t =>
    av ((parents_unique.mp (h.stem.leaf_column h.binary h.leaf) a).mp (t ▸ e))
  exact ⟨by simp [collapse,av,ay],by',by simp [collapse,remap,by'],
    splice_edge.mpr ⟨av,b,trim_edge.mpr ⟨fun t => av t.1,e⟩,rfl⟩⟩

lemma shrinks (e : N.E v b) : collapse v y r v = collapse v y r b := by
  rcases two_choices h.binary h.stem h.arm h.diff e with eq|eq <;>
    subst b <;> simp [collapse]

lemma unique_image (atN : N.Atom) (hi : ¬LevelOne N)
    (e : N.E a b) (g : N.E u w) (av : a ≠ v) (uv : u ≠ v)
    (eq : (collapse v y r a,collapse v y r b) = (collapse v y r u,collapse v y r w)) :
    (a,b) = (u,w) := by
  obtain ⟨p,_,q,_⟩ := h.remains e av
  obtain ⟨s,_,t,_⟩ := h.remains g uv
  rw [p,q,s,t,Prod.mk.injEq] at eq
  obtain ⟨rfl,k⟩ := eq
  simp only [remap] at k
  split_ifs at k
  · subst b w; rfl
  · subst b w; exact (h.clear atN hi e g).elim
  · subst w b; exact (h.clear atN hi g e).elim
  rw [k]

lemma cycle_image (atN : N.Atom) (hi : ¬LevelOne N) (e : (a,b) ∈ cycleArcs N) :
    collapse v y r a = collapse v y r b ∨
    (collapse v y r a,collapse v y r b) ∈ cycleArcs (N.strip v y r) := by
  obtain ⟨g,ng⟩ := mem_cycle.mp e
  have edge : N.E a b := g
  by_cases av : a = v
  · subst a; exact .inl (h.shrinks edge)
  right
  obtain ⟨p,_,q,m⟩ := h.remains edge av
  have gm : (N.strip v y r).E (collapse v y r a) (collapse v y r b) := by rwa [p,q]
  refine mem_cycle.mpr ⟨gm,fun br => br.2 ?_⟩
  have alt : TransGen (undirected (N.arcs.erase (a,b))) a b :=
    by_contra fun w => ng ⟨g,w⟩
  refine strict_of_ne (walk_image (collapse v y r) ?_ alt.to_reflTransGen)
    ((h.binary_strip atN hi).clean.ne gm)
  intro u w t
  obtain ⟨ne,f⟩ := mem_erase.mp t
  by_cases uv : u = v
  · subst u; exact .inl (h.shrinks f)
  obtain ⟨i,_,j,k⟩ := h.remains f uv
  exact .inr (mem_erase.mpr ⟨fun eq => ne (h.unique_image atN hi f edge uv av eq),
    by rw [i,j];exact k⟩)

lemma high_strip (atN : N.Atom) (hi : ¬LevelOne N) : ¬LevelOne (N.strip v y r) := by
  intro low
  refine hi ⟨h.binary,?_⟩
  intro x hx z hz ne path
  have fixed (i : ℕ) (m : i ∈ N.reticulations) : collapse v y r i = i := by
    have iv : i ≠ v := fun eq => h.tree (eq ▸ m)
    have iy : i ≠ y := fun eq => leaf_not_ret h.binary h.leaf (eq ▸ m)
    simp [collapse,iv,iy]
  have p := walk_image (collapse v y r) (fun _ _ e => h.cycle_image atN hi e)
    path.to_reflTransGen
  rw [fixed x hx,fixed z hz] at p
  exact low.2 _ (h.keep_hybrid atN hi hx) _ (h.keep_hybrid atN hi hz) ne (strict_of_ne p ne)

end Sprout

end
end Network
end ReticulateTargets
