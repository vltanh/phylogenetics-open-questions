module

public import IncompleteDistance.Graft

@[expose] public section

namespace IncompleteDistance

open Finset
variable {n : ℕ} {a : Fin n} {T : Tree n a} {C D S : Clade n} {g : ℝ} {x y z r : Fin n}

def collapse (x r i : Fin n) := if i = r then x else i

noncomputable def extra (x r i : Fin n) (g : ℝ) := if i = x ∨ i = r then g else 0

theorem collapse_mem (hx : x ∈ S) (hy : y ∈ insert r S) : collapse x r y ∈ S := by
  unfold collapse; split <;> grind

theorem collapse_eq (h : y ≠ r) : collapse x r y = y := by simp [collapse,h]

def Extends {n : ℕ} {a : Fin n} (T U : Tree n a) (S : Clade n) (x r : Fin n) (g : ℝ) :=
  ∀ i ∈ insert r (insert a S), ∀ j ∈ insert r (insert a S), i ≠ j →
    U.distance i j = T.distance (collapse x r i) (collapse x r j) + extra x r i g + extra x r j g

namespace Frame

private theorem corr (f : Frame T S g) (hr : r ∉ S) (hc : C ∈ T.clades) :
    y ∈ inflate x r C ↔ collapse x r y ∈ C := by
  have h := f.fresh hr hc
  by_cases e : y = r <;> simp [mem_inflate,collapse,e,h]

private theorem graft_lca (f : Frame T S g) (hg : 0 < g) (hx : x ∈ S)
    (hr : r ∉ S) (ha : r ≠ a) (hi : y ∈ insert r S) (hj : z ∈ insert r S) (ne : y ≠ z) :
    (graft T x r g).lca y z = inflate x r (T.lca (collapse x r y) (collapse x r z)) := by
  have w := f.graft_frame hg hx hr ha
  obtain ⟨hc,h1,h2⟩ := f.ancestor (collapse_mem hx hi) (collapse_mem hx hj)
  apply w.lcaEq (inflate_mem x r hc) ((f.corr hr hc).mpr h1) ((f.corr hr hc).mpr h2)
  intro B hb hy hz
  rcases graft_mem.mp hb with e|e|⟨K,hk,rfl⟩
  · simp [e] at hy hz; exact False.elim (ne (hy.trans hz.symm))
  · simp [e] at hy hz; exact False.elim (ne (hy.trans hz.symm))
  exact inflate_mono _ _ (Tree.Valid.below hk ((f.corr hr hk).mp hy) ((f.corr hr hk).mp hz))

private theorem graft_tip (f : Frame T S g) (hr : r ∉ S)
    (hy : y ∈ insert r S) :
    (graft T x r g).height {y} = T.height {collapse x r y} + extra x r y g := by
  by_cases e : y = r
  · simp [e,graft,extra,collapse]
  by_cases k : y = x
  · simp [graft,extra,collapse,k,show x ≠ r from k ▸ e]
  have h := f.inflated_h hr (f.tip y ((mem_insert.mp hy).resolve_left e)) x
  simpa [inflate,Ne.symm k,extra,collapse,k,e] using h

theorem graft_metric (f : Frame T S g) (hg : 0 < g) (hx : x ∈ S)
    (hr : r ∉ S) (ha : r ≠ a) : Extends T (graft T x r g) S x r g := by
  intro i hi j hj ne
  have hax : a ≠ x := Ne.symm (f.neq hx)
  have har := Ne.symm ha
  by_cases ia : i = a
  · subst i
    have hj' : j ∈ insert r S := by grind
    have ja := f.neq (collapse_mem hx hj')
    rw [collapse_eq har]
    simp [Tree.distance,ne,Ne.symm ja,extra,hax,har,f.graft_tip hr hj']
  by_cases ja : j = a
  · subst j
    have hi' : i ∈ insert r S := by grind
    have ia' := f.neq (collapse_mem hx hi')
    rw [collapse_eq har]
    simp [Tree.distance,ia,ia',extra,hax,har,f.graft_tip hr hi']
  have hi' : i ∈ insert r S := by grind
  have hj' : j ∈ insert r S := by grind
  have ci := collapse_mem hx hi'
  have cj := collapse_mem hx hj'
  have lca := f.graft_lca hg hx hr ha hi' hj' ne
  have h := f.inflated_h hr (f.ancestor ci cj).1 x
  simp only [Tree.distance,ne,ia,ja,f.neq ci,f.neq cj,ite_false,lca,h,
    f.graft_tip hr hi',f.graft_tip hr hj']
  split
  next eq =>
    rw [eq]
    have sing : T.lca (collapse x r j) (collapse x r j) = {collapse x r j} :=
      f.lcaEq (f.tip _ cj) (mem_singleton_self _) (mem_singleton_self _)
        (fun _ _ e _ => singleton_subset_iff.mpr e)
    rw [sing]
    ring
  next => ring

theorem graft_recovers (f : Frame T S g) (hx : x ∈ S) (hr : r ∉ S) (C : Clade n) :
    C ∈ T.clades ↔ C ⊆ S ∧ inflate x r C ∈ (graft T x r g).clades := by
  refine ⟨fun h => ⟨(f.inside _ h).2,inflate_mem x r h⟩,?_⟩
  rintro ⟨hs,hm⟩
  have hC : r ∉ C := fun h => hr (hs h)
  have xr : x ≠ r := fun e => hr (e ▸ hx)
  rcases graft_mem.mp hm with h|h|⟨B,hb,e⟩
  · have k : x ∈ inflate x r C := by simp [h]
    have j := mem_inflate.mpr (show r ∈ C ∨ r = r ∧ x ∈ C from .inr ⟨rfl,(meme xr).mp k⟩)
    simp [h,Ne.symm xr] at j
  · have k : r ∈ inflate x r C := by simp [h]
    have j : x ∈ inflate x r C := (meme xr).mpr ((mem_inflate.mp k).resolve_left hC).2
    simp [h,xr] at j
  · have eq := congrArg (fun K : Clade n => K.erase r) e
    simp only [erase_inflate x hC,erase_inflate x (f.fresh hr hb)] at eq
    rwa [← eq]

end Frame

end IncompleteDistance
