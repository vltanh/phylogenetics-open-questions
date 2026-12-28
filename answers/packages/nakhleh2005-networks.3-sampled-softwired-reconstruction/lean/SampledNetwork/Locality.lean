module

public import SampledNetwork.Bridges

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

variable {V W X : Type} [Fintype V] [Fintype W]
  {N : Network V X} {M : Network W X} {u v w x y z a b c p q : V}
  {S : Finset X} {s t : V → V}


namespace Network

def desc (N : Network V X) (s : V → V) (S : Finset X) (v : V) :=
  S.filter fun i => N.Down s v (N.leaf i)

@[simp] lemma mem_desc {i : X} :
    i ∈ N.desc s S x ↔ i ∈ S ∧ N.Down s x (N.leaf i) := mem_filter

lemma project_iff [DecidableEq X] {C : Finset X} :
    C ∈ N.projectedClusters s S ↔ C.Nonempty ∧ C ≠ S ∧ ∃ v, N.desc s S v = C := by
  have eq (v : V) : S.filter (fun i => reach (N.switchArcs s) v (N.leaf i)) = N.desc s S v := by
    ext i
    simp [reach_iff, Down]
  simp only [projectedClusters, eq, mem_filter, mem_image, mem_univ, true_and]
  tauto

lemma at_outlet [DecidableEq V] {e : V × V} {B : Finset V} :
    e ∈ N.selectedOutlets B S ↔
      e.1 ∈ B ∧ N.bridge e.1 e.2 ∧ ∃ i ∈ S, N.Above e.2 (N.leaf i) := by
  simp [selectedOutlets, reach_iff, Above]

lemma block_in [DecidableEq V] (N : Network V X) (x : V) : N.block x ∈ N.blocks :=
  mem_image_of_mem _ (mem_univ x)

namespace binary

variable (h : N.binary)
include h

lemma covers {i : X} (r : N.Down s x (N.leaf i)) (big : 1 < (N.block x).card) :
    ∃ p q, p ∈ N.block x ∧ N.Down s x p ∧ N.bridge p q ∧ N.Above q (N.leaf i) := by
  have out : N.leaf i ∉ N.block x := by
    intro hx
    rw [← block_eq hx, h.leaf_block i, card_singleton] at big
    exact lt_irrefl _ big
  clear big
  induction r using ReflTransGen.head_induction_on with
  | refl => exact (out (N.block_self _)).elim
  | @head u v a r ih =>
    by_cases b : N.bridge u v
    · exact ⟨u, v, N.block_self _, .refl, b, down_above r⟩
    have eq := block_eq (nonbridge a.1 b)
    obtain ⟨p,q,hp,rr,hb,dd⟩ := ih (by rw [eq]; exact out)
    exact ⟨p, q, eq ▸ hp, .head a rr, hb, dd⟩

lemma descend {i : X} (ht : N.legalSwitch t) (a : N.Down t x p)
    (b : N.bridge p q) (d : N.Above q (N.leaf i)) : N.Down t x (N.leaf i) :=
  (a.tail (b.kept h ht)).trans (b.switched h ht d)

lemma desc_sub (ht : N.legalSwitch t)
    (agree : ∀ v ∈ N.block x, N.retic v → s v = t v) :
    N.desc s S x ⊆ N.desc t S x := by
  intro i hi
  obtain ⟨si, r⟩ := mem_desc.mp hi
  refine mem_desc.mpr ⟨si, ?_⟩
  by_cases inside : N.leaf i ∈ N.block x
  · exact h.transfer r inside agree
  have big : 1 < (N.block x).card ∨
      ∃ p q, p ∈ N.block x ∧ N.Down s x p ∧ N.bridge p q ∧ N.Above q (N.leaf i) := by
    rcases r.cases_head with eq|⟨v,a,r'⟩
    · exact (inside (eq ▸ N.block_self x)).elim
    by_cases b : N.bridge x v
    · exact .inr ⟨x, v, N.block_self x, .refl, b, down_above r'⟩
    exact .inl (one_lt_card.mpr ⟨x, N.block_self _, v, nonbridge a.1 b, h.arc_ne a.1⟩)
  obtain ⟨p,q,hp,a,b,d⟩ := big.elim (h.covers r) id
  exact h.descend ht (h.transfer a hp agree) b d

lemma desc_eq (hs : N.legalSwitch s) (ht : N.legalSwitch t)
    (agree : ∀ v ∈ N.block x, N.retic v → s v = t v) :
    N.desc s S x = N.desc t S x :=
  Subset.antisymm (h.desc_sub ht agree) (h.desc_sub hs fun _ hx hv => (agree _ hx hv).symm)

lemma desc_small [DecidableEq V] (hs : N.legalSwitch s) (ht : N.legalSwitch t)
    (big : 1 < (N.block x).card) (few : (N.selectedOutlets (N.block x) S).card < 3)
    (ne : (N.desc s S x).Nonempty) : ∃ v, N.desc t S v = N.desc s S x := by
  obtain ⟨z,hz,entry⟩ := h.entry x
  have sub : N.desc s S x ⊆ N.desc t S z := by
    intro i hi
    obtain ⟨si,r⟩ := mem_desc.mp hi
    obtain ⟨p,q,hp,_,b,d⟩ := h.covers r big
    exact mem_desc.mpr ⟨si,h.descend ht (entry _ ht p hp) b d⟩
  by_cases eq : N.desc t S z ⊆ N.desc s S x
  · exact ⟨z, Subset.antisymm eq sub⟩
  obtain ⟨j,hj,notj⟩ := not_subset.mp eq
  obtain ⟨sj,rj⟩ := mem_desc.mp hj
  have bz : 1 < (N.block z).card := by rwa [block_eq hz]
  obtain ⟨u,v,hu,_,buv,dv⟩ := h.covers rj bz
  rw [block_eq hz] at hu
  have outlet : (u,v) ∈ N.selectedOutlets (N.block x) S :=
    at_outlet.mpr ⟨hu,buv,j,sj,dv⟩
  have no : ¬ N.Down s x u := fun r => notj (mem_desc.mpr ⟨sj,h.descend hs r buv dv⟩)
  obtain ⟨i,hi⟩ := ne
  obtain ⟨si,ri⟩ := mem_desc.mp hi
  obtain ⟨p,q,hp,rp,bpq,dq⟩ := h.covers ri big
  have op : (p,q) ∈ N.selectedOutlets (N.block x) S :=
    at_outlet.mpr ⟨hp,bpq,i,si,dq⟩
  refine ⟨q, Subset.antisymm ?_ ?_⟩
  · intro k hk
    obtain ⟨sk,rk⟩ := mem_desc.mp hk
    exact mem_desc.mpr ⟨sk,h.descend hs rp bpq (down_above rk)⟩
  intro k hk
  obtain ⟨sk,rk⟩ := mem_desc.mp hk
  obtain ⟨a,b,ha,ra,bab,db⟩ := h.covers rk big
  have oa : (a,b) ∈ N.selectedOutlets (N.block x) S :=
    at_outlet.mpr ⟨ha,bab,k,sk,db⟩
  have eq' : (p,q) = (a,b) := by
    by_contra np
    have gap : 2 < (N.selectedOutlets (N.block x) S).card := two_lt_card.mpr
      ⟨_, outlet, _, op, _, oa, fun e => no ((Prod.mk.inj e).1.symm ▸ rp),
        fun e => no ((Prod.mk.inj e).1.symm ▸ ra), np⟩
    omega
  rw [← (Prod.mk.inj eq').2] at db
  exact mem_desc.mpr ⟨sk,bpq.switched h ht db⟩

lemma local_sub [DecidableEq V] [DecidableEq X]
    (hs : N.legalSwitch s) (ht : N.legalSwitch t)
    (same : ∀ B ∈ N.activeBlocks S, ∀ v ∈ B, N.retic v → s v = t v) :
    N.projectedClusters s S ⊆ N.projectedClusters t S := by
  intro C hc
  obtain ⟨ne,proper,x,rfl⟩ := project_iff.mp hc
  refine project_iff.mpr ⟨ne,proper,?_⟩
  by_cases few : (N.selectedOutlets (N.block x) S).card < 3
  · by_cases big : 1 < (N.block x).card
    · exact h.desc_small hs ht big few ne
    refine ⟨x,h.desc_eq ht hs ?_⟩
    intro u hu hh
    have := h.hybrid_block hh
    rw [block_eq hu] at this
    exact (big this).elim
  refine ⟨x, h.desc_eq ht hs ?_⟩
  intro v hv hh
  have big := h.hybrid_block hh
  rw [block_eq hv] at big
  exact (same _ (mem_filter.mpr ⟨N.block_in _, big, not_lt.mp few⟩) _ hv hh).symm

end binary
end Network

namespace Proof
open Network

/-- Lemma `lem:local`. Only active blocks affect projected clusters. -/
theorem local_switching {V X : Type} [Fintype V] [DecidableEq V]
    [Fintype X] [DecidableEq X] (N : Network V X) (hN : N.binaryTreeChild)
    (S : Finset X) (hS : S.Nonempty) (s t : V → V)
    (hs : N.legalSwitch s) (ht : N.legalSwitch t)
    (same : ∀ B ∈ N.activeBlocks S, ∀ v ∈ B, N.retic v → s v = t v) :
    N.projectedClusters s S = N.projectedClusters t S := by
  rcases hS with ⟨_, _⟩
  exact Subset.antisymm (hN.core.local_sub hs ht same)
    (hN.core.local_sub ht hs fun _ hb _ hv hh => (same _ hb _ hv hh).symm)

/-- Lemma `lem:cluster`. A single local switching witnesses any cluster. -/
theorem local_cluster {V X : Type} [Fintype V] [DecidableEq V]
    [Fintype X] [DecidableEq X] (N : Network V X) (hN : N.binaryTreeChild)
    (C : Finset X) (hC : C ∈ N.softwired) :
    (∀ t, N.legalSwitch t → C ∈ N.projectedClusters t Finset.univ) ∨
    (∃ B ∈ N.blocks, 1 < B.card ∧ ∃ s, N.legalSwitch s ∧
      ∀ t, N.legalSwitch t → (∀ v ∈ B, N.retic v → s v = t v) →
        C ∈ N.projectedClusters t Finset.univ) := by
  obtain ⟨s, hs, hc⟩ := (mem_filter.mp hC).2
  obtain ⟨ne, pr, x, ex⟩ := project_iff.mp hc
  by_cases big : 1 < (N.block x).card
  · exact .inr ⟨_, N.block_in x, big, s, hs, fun t ht agree =>
      project_iff.mpr ⟨ne, pr, x, (hN.core.desc_eq ht hs
        (fun _ hv hh => (agree _ hv hh).symm)).trans ex⟩⟩
  left
  intro t ht
  refine project_iff.mpr ⟨ne, pr, x, (hN.core.desc_eq ht hs ?_).trans ex⟩
  intro v hv hh
  have := hN.core.hybrid_block hh
  rw [block_eq hv] at this
  exact (big this).elim

end Proof

end

end SampledNetwork
