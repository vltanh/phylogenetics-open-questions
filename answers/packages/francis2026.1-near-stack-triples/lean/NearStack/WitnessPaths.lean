module

public import NearStack.WitnessClusters

set_option autoImplicit false

@[expose] public section

namespace NearStackProof

open NearStack Finset Relation

namespace Witness

set_option maxHeartbeats 1600000

variable {N : Network} {A : Finset Arc} {u v w x y z : ℤ}

lemma gate {S : Finset ℤ} {e : Arc} (h : ∀ d ∈ N.arcs, d.1 ∈ S → d.2 ∈ S ∨ d = e)
    (ha : N.Switching A) (p : ReflTransGen (rel A) u v) (hu : u ∈ S) (hv : v ∉ S) :
    e ∈ A := by
  by_contra ne
  exact hv (closed_below (fun d hd h₁ => (h d (ha.1 hd) h₁).resolve_right (fun h₂ => ne (h₂ ▸ hd))) p hu)

lemma upstream {S : Finset ℤ} (h : ∀ d ∈ N.arcs, d.2 ∈ S → d.1 ∈ S) (ha : N.Switching A)
    (p : ReflTransGen (rel A) u v) (hv : v ∈ S) : u ∈ S :=
  closed_above (fun d hd => h d (ha.1 hd)) p hv

lemma root_reach (N : Network) (r : ℤ → ℕ) (hr : ∀ e ∈ N.arcs, r e.1 < r e.2)
    (h : ∀ v ∈ N.nodes, v ≠ N.root → ∃ e ∈ N.arcs, e.2 = v) (ha : N.Switching A)
    (x : ℤ) (hx : x ∈ N.nodes) : ReflTransGen (rel A) N.root x := by
  induction x using WellFounded.induction (measure r).wf with
  | h x ih =>
    rcases eq_or_ne x N.root with rfl|ne
    · exact .refl
    have hr' : ∃ v, (v,x) ∈ A := by
      by_cases hi : N.inDegree x = 2
      · exact survives ha (mem_filter.mpr ⟨hx,hi⟩)
      obtain ⟨⟨u,v⟩,he,e⟩ := h _ hx ne
      change v = x at e
      subst v
      exact ⟨u,ha.2.1 _ he hi⟩
    obtain ⟨v,hv⟩ := hr'
    have hm : v ∈ N.nodes := mem_insert_of_mem (mem_union_left _
      (mem_image.mpr ⟨(v,x),ha.1 hv,rfl⟩))
    exact .tail (ih v (hr (v,x) (ha.1 hv)) hm) hv

lemma close_ancestor (h : ∀ e ∈ N.arcs, e.2 = x → e.1 = y)
    (ha : N.Switching A) (p : ReflTransGen (rel A) u x) (hne : u ≠ x) :
    ReflTransGen (rel A) u y := by
  obtain ⟨v,p',a⟩ := (ReflTransGen.cases_tail p).resolve_left (Ne.symm hne)
  exact (show v = y from h (v,x) (ha.1 a) rfl) ▸ p'

lemma leaf_start (h : ∀ e ∈ N.arcs, e.1 ≠ x) (ha : N.Switching A)
    (p : ReflTransGen (rel A) u y) (hne : x ≠ y) : u ≠ x := by
  rintro rfl
  obtain ⟨v,hv,_⟩ := (ReflTransGen.cases_head p).resolve_left hne
  exact h (_,v) (ha.1 hv) rfl

end Witness
end NearStackProof
