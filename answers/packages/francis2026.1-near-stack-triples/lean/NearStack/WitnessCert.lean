module

public import NearStack.Defs

set_option autoImplicit false

@[expose] public section

namespace NearStackProof

open NearStack Finset Relation

namespace Witness

variable {N : Network} {A : Finset Arc} {u v w x y z : ℤ}

lemma rank_mono {r : ℤ → ℕ} (h : ∀ e ∈ A, r e.1 < r e.2)
    (p : TransGen (rel A) u v) : r u < r v := by
  induction p with
  | single a => exact h _ a
  | tail _ a ih => exact ih.trans (h _ a)

lemma closed_above {S : Finset ℤ} (h : ∀ e ∈ A, e.2 ∈ S → e.1 ∈ S)
    (p : ReflTransGen (rel A) u v) (hv : v ∈ S) : u ∈ S := by
  induction p with
  | refl => exact hv
  | tail _ a ih => exact ih (h _ a hv)

lemma closed_below {S : Finset ℤ} (h : ∀ e ∈ A, e.1 ∈ S → e.2 ∈ S)
    (p : ReflTransGen (rel A) u v) (hu : u ∈ S) : v ∈ S := by
  induction p with
  | refl => exact hu
  | tail _ a ih => exact h _ a ih

def parents (N : Network) : Finset ℤ :=
  (N.arcs.filter fun e => e.2 ∈ N.retics).image Prod.fst

lemma normal_cert (N : Network) (r : ℤ → ℕ) (cut : Arc → Finset ℤ)
    (h₀ : N.inDegree N.root = 0) (h₁ : N.outDegree N.root = 2)
    (hr : ∀ e ∈ N.arcs, r e.1 < r e.2)
    (hd : ∀ v ∈ N.nodes, v ≠ N.root →
    (N.inDegree v = 1 ∧ (N.outDegree v = 0 ∨ N.outDegree v = 2)) ∨
      (N.inDegree v = 2 ∧ N.outDegree v = 1))
    (hc : ∀ v ∈ N.nodes, N.outDegree v ≠ 0 →
      ∃ e ∈ N.arcs, e.1 = v ∧ N.inDegree e.2 = 1)
    (hs : ∀ e ∈ N.arcs, e.1 ∉ cut e ∧ e.2 ∈ cut e ∧
      ∀ d ∈ N.arcs, d ≠ e → d.2 ∈ cut e → d.1 ∈ cut e)
    (hn : ∀ e ∈ N.arcs, e.1 ∈ parents N → e.2 ∉ parents N) :
    N.Normal ∧ N.NoNearSiblings := by
  refine ⟨⟨h₀,.inl h₁,fun _ p => (rank_mono hr p).false,hd,?_,?_⟩,?_⟩
  · intro v hv ho
    obtain ⟨⟨w,x⟩,he,rfl,hx⟩ := hc v hv ho
    exact ⟨x,he,hx⟩
  · intro e he p
    obtain ⟨hu,hv,h⟩ := hs e he
    refine hu (closed_above ?_ p.to_reflTransGen hv)
    intro d hd'
    exact h d (mem_erase.mp hd').2 (mem_erase.mp hd').1
  · intro p q u v _ _ _ _ _ hu hv h₁ h₂ h₃
    exact hn (p,q) h₂ (mem_image.mpr ⟨(p,u),mem_filter.mpr ⟨h₁,hu⟩,rfl⟩)
      (mem_image.mpr ⟨(q,v),mem_filter.mpr ⟨h₃,hv⟩,rfl⟩)

lemma cherry_free (N : Network)
    (h : ∀ e ∈ N.arcs, e.2 ∈ N.leaves →
      ∀ d ∈ N.arcs, d.1 = e.1 → d.2 ∈ N.leaves → d.2 = e.2) :
    ∀ a b, ¬ N.Cherry a b := by
  rintro a b ⟨ne,ha,hb,p,pa,pb⟩
  exact ne (h (p,b) pb hb (p,a) pa rfl ha)

lemma cherry_only (N : Network) (test : ℤ → ℤ → Prop)
    (h : ∀ e ∈ N.arcs, e.2 ∈ N.leaves → ∀ d ∈ N.arcs, d.1 ∈ N.retics →
      d.2 ∈ N.leaves → (e.1,d.1) ∈ N.arcs → test e.2 d.2)
    (a b : ℤ) (ha : N.ReticCherry a b) : test a b := by
  obtain ⟨_,_,ha,hb,p,r,hr,pa,rb,pr,_⟩ := ha
  exact h (p,a) pa ha (r,b) rb hr hb pr

def Cluster (N : Network) (S : Finset ℤ) : Prop :=
  ∃ A v, N.Switching A ∧ ∀ x, x ∈ S ↔ ReflTransGen (rel A) v x

lemma cluster_cert (N : Network) (r : ℤ → ℕ) (hr : ∀ e ∈ N.arcs, r e.1 < r e.2)
    (missing : Finset Arc) (v : ℤ) (S : Finset ℤ)
    (hs : N.Switching (N.arcs \ missing)) (hv : v ∈ S)
    (hi : ∀ x ∈ S, x ≠ v → ∃ e ∈ N.arcs \ missing, e.2 = x ∧ e.1 ∈ S)
    (ho : ∀ e ∈ N.arcs \ missing, e.1 ∈ S → e.2 ∈ S) : Cluster N S := by
  refine ⟨_,v,hs,fun x => ⟨?_,fun p => closed_below ho p hv⟩⟩
  induction x using WellFounded.induction (measure r).wf with
  | h x ih =>
    intro hx
    rcases eq_or_ne x v with rfl|ne
    · exact .refl
    obtain ⟨⟨y,z⟩,he,e,hy⟩ := hi x hx ne
    change z = x at e
    subst z
    exact .tail (ih y (hr (y,x) (mem_sdiff.mp he).1) hy) he

lemma Cluster.triple {S : Finset ℤ} (h : Cluster N S)
    (ne : x ≠ y) (hx : x ∈ N.leaves) (hy : y ∈ N.leaves) (hz : z ∈ N.leaves)
    (hu : x ∈ S) (hv : y ∈ S) (hw : z ∉ S) : N.HasTriple x y z := by
  obtain ⟨A,v,ha,hs⟩ := h
  exact ⟨ne,fun e => hw (e ▸ hv),fun e => hw (e ▸ hu),hx,hy,hz,A,v,ha,
    (hs x).mp hu,(hs y).mp hv,fun hz' => hw ((hs z).mpr hz')⟩

lemma forced (ha : N.Switching A)
    (he : (x,y) ∈ N.arcs) (hy : N.inDegree y ≠ 2) :
    ReflTransGen (rel A) x y := .single (ha.2.1 _ he hy)

lemma survives (ha : N.Switching A) (hv : v ∈ N.retics) :
    ∃ u, (u,v) ∈ A := by
  obtain ⟨⟨i,j⟩,he⟩ := card_pos.mp ((ha.2.2 v hv).symm ▸ Nat.one_pos :
    0 < (A.filter fun e => e.2 = v).card)
  obtain ⟨h,e⟩ := mem_filter.mp he
  change j = v at e
  exact ⟨i,e ▸ h⟩

end Witness
end NearStackProof
