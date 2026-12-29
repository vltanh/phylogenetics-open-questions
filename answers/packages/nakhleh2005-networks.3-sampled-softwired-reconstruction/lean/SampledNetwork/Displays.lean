module

public import SampledNetwork.Routes

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

variable {V W X : Type} [Fintype V] [Fintype W]
  {N : Network V X} {M : Network W X} {u v w x y z a b c p q : V}
  {S : Finset X} {s t : V → V}

variable {i j : X} {τ : V → ℕ}
namespace Network

variable [Fintype X] {C D : Finset X}
variable [DecidableEq X]


lemma binary.realized (h : N.binary) (hs : N.legalSwitch s) (m : C ∈ N.report s) :
    C.Nonempty ∧ ∃ v : N.Solid, N.desc s univ v.val = C := by
  obtain ⟨ne,u,rfl⟩ := (h.report_iff hs).mp m
  obtain ⟨i,hi⟩ := ne
  obtain ⟨v,e⟩ := h.exit u
  have uv := (h.selected e (h.leaf_solid _) (mem_desc.mp hi).2).1
  refine ⟨⟨i,hi⟩,⟨v,e.tip⟩,?_⟩
  ext j
  simp only [mem_desc,mem_univ,true_and]
  exact ⟨uv.trans,fun g => (h.selected e (h.leaf_solid j) g).2⟩

lemma Match.same_tree {f : N.Solid ≃ M.Solid} (e : Match N M f) (h : N.binary) (g : M.binary)
    (hs : N.legalSwitch s) :
    ∃ r, M.legalSwitch r ∧ N.projectedClusters s univ = M.projectedClusters r univ := by
  obtain ⟨r,hr,tr⟩ := e.route h g s
  have common (u : N.Solid) : N.desc s univ u.val = M.desc r univ (f u).val := by
    ext i
    simp only [mem_desc,mem_univ,true_and]
    let v : N.Solid := ⟨N.leaf i,h.leaf_solid i⟩
    have d := e.paths h g hs tr u v
    rw [(e.leaves v i).mp rfl] at d
    exact d
  refine ⟨r,hr,?_⟩
  ext C
  constructor
  · intro a
    obtain ⟨ne,v,b⟩ := h.realized hs (mem_report.mpr (.inr a))
    exact project_iff.mpr ⟨ne,(project_iff.mp a).2.1,_,(common v).symm.trans b⟩
  intro a
  obtain ⟨ne,v,b⟩ := g.realized hr (mem_report.mpr (.inr a))
  obtain ⟨u,rfl⟩ := f.surjective v
  exact project_iff.mpr ⟨ne,(project_iff.mp a).2.1,_,(common u).trans b⟩

variable [DecidableEq V] [DecidableEq W]

lemma Match.displays {f : N.Solid ≃ M.Solid} (e : Match N M f) (h : N.binary) (g : M.binary) :
    N.restrictions univ ⊆ M.restrictions univ := by
  intro D hd
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
  obtain ⟨r,hr,q⟩ := e.same_tree h g (mem_filter.mp hs).2
  exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,q.symm⟩

lemma same_pairs (eq : N.restrictions univ = M.restrictions univ) :
    N.possible ⊆ M.possible := by
  rintro ⟨C,D⟩ m
  obtain ⟨s,hs,a,b⟩ := mem_possible.mp m
  have tree : N.projectedClusters s univ ∈ M.restrictions univ := by
    rw [← eq]
    exact mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩
  obtain ⟨r,hr,e⟩ := mem_image.mp tree
  refine mem_possible.mpr ⟨r,(mem_filter.mp hr).2,?_⟩
  unfold report at *
  rw [e]
  exact ⟨a,b⟩

end Network

namespace Proof

/-- Theorem `thm:equivalence`. Equal full displays are exactly equality up to stack compression. -/
theorem displays_iff {V W X : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    (N : Network V X) (M : Network W X) (hn : N.binary) (hm : M.binary)
    (τ : V → ℕ) (σ : W → ℕ) (tn : N.temporal τ) (tm : M.temporal σ) :
    N.restrictions univ = M.restrictions univ ↔ N.skeletonIso M := by
  constructor
  · intro e
    apply compressed_identification N M hn hm τ σ tn tm
    rw [← decode_pairs N hn τ tn _ hn.required_subset (Subset.refl _),
      ← decode_pairs M hm σ tm _ hm.required_subset (Subset.refl _),
      Subset.antisymm (Network.same_pairs e) (Network.same_pairs e.symm)]
  rintro ⟨f,a,b,c⟩
  have e : Network.Match N M f := ⟨a,b,c⟩
  exact Subset.antisymm (e.displays hn hm) (e.reverse.displays hm hn)

end Proof

end

end SampledNetwork
