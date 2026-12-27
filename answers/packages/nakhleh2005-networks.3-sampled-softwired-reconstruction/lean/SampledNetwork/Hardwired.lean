module

public import SampledNetwork.Exits

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

variable {V W X : Type} [Fintype V] [Fintype W]
  {N : Network V X} {M : Network W X} {u v w x y z a b c p q : V}
  {S : Finset X} {s : V → V}

variable {i j : X} {τ : V → ℕ}
namespace Network

variable [Fintype X] {C D : Finset X}


@[simp] lemma mem_wired : i ∈ N.wired x ↔ N.Above x (N.leaf i) := by
  simp [wired,reach_iff,Above]

lemma wires (e : N.Above u v) : N.wired v ⊆ N.wired u :=
  fun _ h => mem_wired.mpr (e.trans (mem_wired.mp h))

lemma desc_subset (N : Network V X) (s : V → V) (x : V) :
    N.desc s univ x ⊆ N.wired x :=
  fun _ h => mem_wired.mpr (down_above (mem_desc.mp h).2)

namespace binary

variable (h : N.binary)
include h

lemma wired_exit (e : N.Exit u v) : N.wired u = N.wired v :=
  Subset.antisymm (fun _ m => mem_wired.mpr (h.directed e (h.leaf_solid _) (mem_wired.mp m)))
    (wires e.path)

lemma wired_root : N.wired N.root = univ :=
  eq_univ_of_forall fun _ => mem_wired.mpr (h.rooted _)

lemma wired_leaf [DecidableEq X] (i : X) : N.wired (N.leaf i) = {i} := by
  ext j
  rw [mem_wired,mem_singleton]
  constructor
  · intro a
    rcases a.cases_head with e|⟨_,b,_⟩
    · exact N.leaf.injective e.symm
    exact (Nat.ne_of_gt (positive_out b) (h.leaf_out _)).elim
  rintro rfl
  exact .refl

lemma wired_nonempty (u : V) : (N.wired u).Nonempty := by
  obtain ⟨v,e⟩ := h.exit u
  obtain ⟨i,d⟩ := h.visible e.tip
  exact ⟨i,mem_wired.mpr (e.path.trans (line_above d))⟩

lemma wired_repr [DecidableEq X] (e : C ∈ N.hierarchy) : ∃ v, ¬N.retic v ∧ N.wired v = C := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp e
  obtain ⟨v,g⟩ := h.exit u
  exact ⟨v,g.tip,(h.wired_exit g).symm⟩

variable (t : N.temporal τ)
include t

lemma sister_separation (a : N.skeletonArc u v) (b : N.skeletonArc u w)
    (ne : v ≠ w) (e : N.Line w (N.leaf i)) : i ∉ N.wired v := by
  intro mem
  rcases above_line (mem_wired.mp mem) e with d|d
  · exact ne (h.between t b a.path d a.2.1 (a.ne h))
  exact ne (h.between t a b.path (line_above d) b.2.1 (b.ne h)).symm

lemma immediate_strict (a : N.arc u v) (n : ¬N.retic u) : N.wired v ⊂ N.wired u := by
  obtain ⟨w,ne,b,_⟩ := h.binary_children n a
  obtain ⟨x,e⟩ := h.exit v
  obtain ⟨y,f⟩ := h.exit w
  have left := skel_iff.mpr ⟨n,v,a,e⟩
  have right := skel_iff.mpr ⟨n,w,b,f⟩
  obtain ⟨i,m⟩ := h.visible f.tip
  rw [h.wired_exit e]
  exact ⟨wires left.path,fun sub => h.sister_separation t left right (h.distinct n a b ne e f)
    m (sub (mem_wired.mpr (right.path.trans (line_above m))))⟩

lemma strictly (n : ¬N.retic u) (e : N.Above u v) (ne : u ≠ v) :
    N.wired v ⊂ N.wired u := by
  rcases e.cases_head with eq|⟨w,a,d⟩
  · exact (ne eq).elim
  exact Finset.ssubset_of_subset_of_ssubset (wires d) (h.immediate_strict t a n)

lemma order (nv : ¬N.retic v) (e : N.wired v ⊆ N.wired u) : N.Above u v := by
  obtain ⟨i,m⟩ := h.visible nv
  rcases above_line (mem_wired.mp (e (mem_wired.mpr (line_above m)))) m with a|a
  · exact a
  by_cases eq : v = u
  · exact eq ▸ ReflTransGen.refl
  exact ((h.strictly t nv (line_above a) eq).2 e).elim

lemma faithful (nu : ¬N.retic u) (nv : ¬N.retic v) (eq : N.wired u = N.wired v) :
    u = v := h.antisymm (h.order t nv eq.ge) (h.order t nu eq.le)

lemma hasse [DecidableEq X] (nu : ¬N.retic u) (nv : ¬N.retic v) :
    N.skeletonArc u v ↔ N.wired v ⊂ N.wired u ∧
      ∀ C ∈ N.hierarchy, C ⊂ N.wired u → N.wired v ⊆ C → C = N.wired v := by
  constructor
  · intro a
    refine ⟨h.strictly t nu a.path (a.ne h),?_⟩
    intro C hc d e
    obtain ⟨w,nw,rfl⟩ := h.wired_repr hc
    have ne : u ≠ w := by rintro rfl; exact d.2 (Subset.refl _)
    rw [h.between t a (h.order t nw d.1) (h.order t nv e) nw ne]
  rintro ⟨d,maximal⟩
  rcases (h.order t nv d.1).cases_head with eq|⟨x,a,b⟩
  · exact (d.2 (eq ▸ Subset.refl _)).elim
  obtain ⟨y,e⟩ := h.exit x
  have eq := maximal _ (mem_image_of_mem _ (mem_univ x)) (h.immediate_strict t a nu) (wires b)
  rw [h.wired_exit e] at eq
  rw [← h.faithful t e.tip nv eq]
  exact skel_iff.mpr ⟨nu,x,a,e⟩

omit [Fintype X] t in
lemma separate_arms (a : N.switchArcs s u v) (b : N.switchArcs s u w)
    (ne : v ≠ w) (d : N.Down s v x) (e : N.Down s w x) : False := by
  rcases h.comparable d e with f|f
  · rcases h.down_last b f with eq|r
    · exact ne eq
    exact h.no_return a.1 (down_above r)
  rcases h.down_last a f with eq|r
  · exact ne eq.symm
  exact h.no_return b.1 (down_above r)

lemma no_escape (nv : ¬N.retic v) (below : N.Down s u v)
    (inside : N.desc s univ u ⊆ N.wired v) (r : N.Down s u (N.leaf i)) :
    N.Down s v (N.leaf i) := by
  induction below using ReflTransGen.head_induction_on with
  | refl => exact r
  | @head x y a d ih =>
    have ne : x ≠ v := by rintro rfl; exact h.no_return a.1 (down_above d)
    rcases r.cases_head with eq|⟨z,b,w⟩
    · rw [eq] at a
      exact (Nat.ne_of_gt (positive_out a.1) (h.leaf_out _)).elim
    by_cases yz : y = z
    · subst z
      exact ih (fun j hj =>
        inside (mem_desc.mpr ⟨mem_univ j,.head a (mem_desc.mp hj).2⟩)) w
    have nx : ¬N.retic x := fun n => yz (one_ch (h.retic_out n) a.1 b.1)
    obtain ⟨k,f⟩ := h.exit z
    obtain ⟨g,_⟩ := h.selected f (h.leaf_solid i) w
    obtain ⟨j,m⟩ := h.visible f.tip
    have jk := mem_wired.mp (inside (mem_desc.mpr ⟨mem_univ j,
      .head b (g.trans (line_down s m))⟩))
    have to_v : N.Down s z v := by
      rcases above_line jk m with ev|ev
      · have kv := h.between t (skel_iff.mpr ⟨nx,z,b.1,f⟩)
          (down_above (.head a d)) ev nv ne
        exact kv.symm ▸ g
      exact g.trans (line_down s ev)
    exact (h.separate_arms a b yz d to_v).elim

lemma fixed (nv : ¬N.retic v) (eq : N.desc s univ x = N.wired v) :
    N.desc s univ v = N.wired v := by
  apply Subset.antisymm (N.desc_subset _ _)
  obtain ⟨i,a⟩ := h.visible nv
  have m := (mem_desc.mp (show i ∈ N.desc s univ x by
    rw [eq]; exact mem_wired.mpr (line_above a))).2
  intro j hj
  have r := (mem_desc.mp (show j ∈ N.desc s univ x from eq.symm ▸ hj)).2
  refine mem_desc.mpr ⟨mem_univ j,?_⟩
  rcases down_line m a with e|e
  · exact h.no_escape t nv e eq.le r
  exact (line_down s e).trans r

end binary
end Network

end

end SampledNetwork
