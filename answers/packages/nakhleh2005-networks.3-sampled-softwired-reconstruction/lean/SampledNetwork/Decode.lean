module

public import SampledNetwork.Joint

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


variable [DecidableEq X] {Q : Finset (Duo X)}

@[simp] lemma mem_required : (C,D) ∈ N.required ↔
    ∃ u v, N.arc u v ∧ N.wired u = C ∧ N.wired v = D := by
  simp [required,Prod.exists]

@[simp] lemma mem_possible : (C,D) ∈ N.possible ↔ N.cooccurs C D := by
  simp [possible]

lemma binary.required_subset (h : N.binary) : N.required ⊆ N.possible := by
  rintro ⟨C,D⟩ m
  obtain ⟨u,v,a,rfl,rfl⟩ := mem_required.mp m
  obtain ⟨s,hs,f⟩ := h.joint a
  exact mem_possible.mpr ⟨s,hs,f s hs (fun _ _ _ => rfl)⟩

omit [DecidableEq X] in
lemma decode_iff : C ∈ decode Q ↔ ReflTransGen (maximalPair Q) univ C := by
  simp [decode,reach_iff]

namespace binary

variable (h : N.binary) (ht : N.temporal τ) (lo : N.required ⊆ Q) (up : Q ⊆ N.possible)
include h ht lo up

lemma largest (a : N.arc u v) (n : ¬N.retic u) :
    maximalPair Q (N.wired u) (N.wired v) := by
  obtain ⟨w,d⟩ := h.exit v
  have edge := skel_iff.mpr ⟨n,v,a,d⟩
  refine ⟨h.immediate_strict ht a n,lo (mem_required.mpr ⟨u,v,a,rfl,rfl⟩),?_⟩
  intro C cu vc m
  obtain ⟨y,b,sub⟩ := h.contained ht n cu (mem_possible.mp (up m))
  have eq := ((h.hasse ht n d.tip).mp edge).2 (N.wired y)
    (mem_image_of_mem _ (mem_univ y)) (h.immediate_strict ht b n)
    (by rw [← h.wired_exit d]; exact Subset.trans vc sub)
  rw [← h.wired_exit d] at eq
  exact Subset.antisymm (eq ▸ sub) vc

lemma identified : decode Q = N.hierarchy := by
  apply Subset.antisymm
  · intro C hc
    rw [decode_iff] at hc
    induction hc with
    | refl => exact mem_image.mpr ⟨_,mem_univ _,h.wired_root⟩
    | @tail C D _ p ih =>
      obtain ⟨u,n,rfl⟩ := h.wired_repr ih
      obtain ⟨v,b,sub⟩ := h.contained ht n p.1 (mem_possible.mp (up p.2.1))
      exact mem_image.mpr ⟨v,mem_univ _,p.2.2 _ (h.immediate_strict ht b n)
        sub (lo (mem_required.mpr ⟨u,v,b,rfl,rfl⟩))⟩
  intro C hc
  obtain ⟨v,hn,rfl⟩ := mem_image.mp hc
  clear hn hc
  apply decode_iff.mpr
  induction h.rooted v with
  | refl => rw [h.wired_root]
  | @tail u w _ a ih =>
    by_cases n : N.retic u
    · obtain ⟨z,d⟩ := h.exit w
      rwa [h.wired_exit d,← h.wired_exit (.next n a d)]
    exact ih.tail (h.largest ht lo up a n)

end binary

lemma skeleton_of_hierarchy {σ : W → ℕ} (hn : N.binary) (hm : M.binary)
    (tn : N.temporal τ) (tm : M.temporal σ) (eq : N.hierarchy = M.hierarchy) :
    N.skeletonIso M := by
  let A := {u : V // ¬N.retic u}
  let B := {w : W // ¬M.retic w}
  have pre (u : A) : ∃ w : B, N.wired u.val = M.wired w.val := by
    obtain ⟨w,n,e⟩ := hm.wired_repr (show N.wired u.val ∈ M.hierarchy by
      rw [← eq]; exact mem_image_of_mem _ (mem_univ u.val))
    exact ⟨⟨w,n⟩,e.symm⟩
  choose f matchf using pre
  have inj : Function.Injective f := by
    intro u v e
    apply Subtype.ext
    apply hn.faithful tn u.property v.property
    rw [matchf,matchf v,e]
  have surj : Function.Surjective f := by
    intro w
    obtain ⟨v,n,e⟩ := hn.wired_repr (show M.wired w.val ∈ N.hierarchy by
      rw [eq]; exact mem_image_of_mem _ (mem_univ w.val))
    let u : A := ⟨v,n⟩
    exact ⟨u,Subtype.ext (hm.faithful tm (f u).property w.property ((matchf u).symm.trans e))⟩
  refine ⟨Equiv.ofBijective f ⟨inj,surj⟩,?_,?_,?_⟩
  · intro u
    change u.val = N.root ↔ (f u).val = M.root
    constructor
    · intro e
      apply hm.faithful tm (f u).property hm.root_solid
      rw [← matchf,e,hn.wired_root,hm.wired_root]
    intro e
    apply hn.faithful tn u.property hn.root_solid
    rw [matchf,e,hm.wired_root,hn.wired_root]
  · intro u i
    change u.val = N.leaf i ↔ (f u).val = M.leaf i
    constructor
    · intro e
      apply hm.faithful tm (f u).property (hm.leaf_solid i)
      rw [← matchf,e,hn.wired_leaf,hm.wired_leaf]
    intro e
    apply hn.faithful tn u.property (hn.leaf_solid i)
    rw [matchf,e,hm.wired_leaf,hn.wired_leaf]
  intro u v
  change N.skeletonArc u.val v.val ↔ M.skeletonArc (f u).val (f v).val
  rw [hn.hasse tn u.property v.property,hm.hasse tm (f u).property (f v).property,
    matchf u,matchf v,eq]

end Network

namespace Proof

/-- Theorem `thm:decode`. Nested reports recover the full hardwired family. -/
theorem decode_pairs {V X : Type} [Fintype V] [Fintype X] [DecidableEq X]
    (N : Network V X) (hN : N.binary) (τ : V → ℕ) (ht : N.temporal τ)
    (Q : Finset (Duo X)) (lo : N.required ⊆ Q) (up : Q ⊆ N.possible) :
    decode Q = N.hierarchy := hN.identified ht lo up

/-- Theorem `thm:skeleton`. The hardwired family determines the compressed labelled digraph. -/
theorem compressed_identification {V W X : Type} [Fintype V] [Fintype W]
    [Fintype X] [DecidableEq X] (N : Network V X) (M : Network W X)
    (hn : N.binary) (hm : M.binary) (τ : V → ℕ) (σ : W → ℕ)
    (tn : N.temporal τ) (tm : M.temporal σ) (eq : N.hierarchy = M.hierarchy) :
    N.skeletonIso M := Network.skeleton_of_hierarchy hn hm tn tm eq

end Proof

end

end SampledNetwork
