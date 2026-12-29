module

public import NearStack.RecRigidity

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset
namespace Recognition

variable {N M : Network} {A B : Finset Arc} {p q r t u v w x y z a b c d g i j : ℤ} {W : Finset ℤ}

def Fixed (N : Network) (A B : Finset Arc) (r : ℤ) :=
  ∀ x y, ¬ R N.arcs r y → (R A x y ↔ R B x y)

lemma fixed_of_incoming (ha : N.Switching A) (hb : N.Switching B)
    (h : ∀ x y, ¬ R N.arcs r y → (rel A x y ↔ rel B x y)) : Fixed N A B r := by
  have sub {C D : Finset Arc} (hc : N.Switching C)
      (k : ∀ x y, ¬ R N.arcs r y → (rel C x y → rel D x y))
      {x y} (hy : ¬ R N.arcs r y) (t : R C x y) : R D x y := by
    induction t with
    | refl => exact .refl
    | @tail i j _ e ih =>
      exact (ih (fun f => hy (f.tail (hc.1 e)))).tail (k _ _ hy e)
  exact fun _ _ hy => ⟨sub ha (fun _ _ f => (h _ _ f).mp) hy,
    sub hb (fun _ _ f => (h _ _ f).mpr) hy⟩

lemma Change.fixed (ch : Change A B r) (ha : N.Switching A) (hb : N.Switching B) :
    Fixed N A B r :=
  fixed_of_incoming ha hb (fun _ _ h => (ch _ _ (fun he => h (he ▸ .refl))).symm)

lemma cone (hN : N.Normal) (ha : N.Switching A) (e : rel N.arcs p r) :
    ∃ B, N.Switching B ∧ rel B p r ∧ Fixed N A B r ∧
      ∀ y, R N.arcs r y → R B r y := by
  classical
  obtain ⟨B,hb,h⟩ := switch_choose hN
      (fun u x => if x = r then u = p else if R N.arcs r x then R N.arcs r u else rel A u x)
      (by
        intro x hx hn
        by_cases he : x = r
        · exact ⟨p,he ▸ e,by simp [he]⟩
        by_cases ht : R N.arcs r x
        · obtain ⟨v,hv,f⟩ := ht.cases_tail.resolve_left he
          exact ⟨v,f,by simpa [he,ht] using hv⟩
        obtain ⟨v,f⟩ := switched_step hN ha hx hn
        exact ⟨v,ha.1 f,by simpa [he,ht] using f⟩)
  obtain ⟨v,f⟩ := switched_step hN hb (head_node e) (head_nonroot hN e)
  have hv : v = p := by simpa using h v r f
  refine ⟨B,hb,hv ▸ f,fixed_of_incoming ha hb ?_,?_⟩
  · intro x y hy
    have ne : y ≠ r := fun he => hy (he ▸ .refl)
    have aux (z) (k : rel B z y) : rel A z y := by simpa [ne,hy] using h z y k
    refine ⟨fun t => ?_,aux _⟩
    have k : rel N.arcs x y := ha.1 t
    obtain ⟨z,w⟩ := switched_step hN hb (head_node k) (head_nonroot hN k)
    exact switch_parent hN ha (aux z w) t ▸ w
  · intro y hy
    have yn : y ∈ N.nodes := by
      rcases hy.cases_tail with hy|⟨_,_,e'⟩
      · exact hy ▸ head_node e
      exact head_node e'
    revert hy
    refine depth_induction hN (fun z => R N.arcs r z → R B r z) ?_ y yn
    intro z hz ih k
    by_cases he : z = r
    · exact he ▸ .refl
    obtain ⟨_,_,g⟩ := k.cases_tail.resolve_left he
    obtain ⟨w,ew⟩ := switched_step hN hb hz (head_nonroot hN g)
    exact (ih w (hb.1 ew) (by simpa [he,k] using h w z ew)).tail ew

lemma cluster_at (hN : N.Normal) (hv : v ∈ N.nodes) (hx : R N.arcs v x) (hy : R N.arcs v y)
    (hz : ¬ R N.arcs v z) (hl : z ∈ N.leaves) : Pair N x y z := by
  have vn : v ≠ N.root := fun h => hz (h ▸ root_reachable hN (mem_filter.mp hl).1)
  obtain ⟨p,e⟩ := predecessor hN hv vn
  obtain ⟨A,ha⟩ := bare_switch hN
  obtain ⟨B,hb,_,_,k⟩ := cone hN ha e
  exact ⟨B,hb,v,k _ hx,k _ hy,fun h => hz (reach_lift hb.1 h)⟩

end Recognition
end NearStackProof
