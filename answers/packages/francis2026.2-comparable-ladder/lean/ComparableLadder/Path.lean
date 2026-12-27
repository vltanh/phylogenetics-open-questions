module

public import ComparableLadder.ForkDefs
public import ComparableLadder.LadderPath

@[expose] public section

namespace ComparableLadder

namespace Net
namespace Proof

variable {N : Net} {S T : Set ℕ} {u v w t p q r x y z a b c d l : ℕ}

theorem parent_ne (H : N.normal) (e : N.edge p r) : p ≠ r :=
  fun he => (H.growth e).ne (congrArg N.rank he)

theorem rooted_parent (hu : N.reaches N.root u) (he : N.root ≠ u) :
    ∃ v, N.edge v u := by
  obtain ⟨v,_,e⟩ := path.back hu he
  exact ⟨v,e⟩

theorem below_root (H : N.normal) (e : N.edge p r) : N.root ≠ r := by
  intro he
  subst r
  exact H.first p e

theorem not_parent (H : N.normal) (hr : N.retic r) (e : N.edge p r) : ¬ N.retic p :=
  fun hp => H.unstack e hp hr

theorem dominates (H : N.normal) (t₁ : N.tree p l) : N.visible p l :=
  fun _ h => (t₁.force H h).1.last

theorem touch (h : N.path S N.root v) (hv : N.visible x v) :
    N.path S N.root x ∧ N.path S x v :=
  hv {i | N.path S N.root i ∧ N.path S i v} (h.bound fun _ a b => ⟨a,b⟩)

theorem visible_sub (hy : N.visible p y) (hx : N.visible y x) : N.visible p x :=
  fun _ h => hy _ (touch h hx).1

theorem visible_reach (H : N.normal) (hx : x ∈ N.X) (hv : N.visible p x) :
    N.reaches p x := (touch (H.leaves _ hx) hv).2

theorem visible_split (h : N.path S u v) (hv : N.visible x v) :
    N.visible x u ∨ N.path S u x := by
  by_cases hu : N.visible x u
  · exact .inl hu
  right
  unfold visible at hu
  push Not at hu
  obtain ⟨T,ht,hn⟩ := hu
  let A := {i | N.path S u i}
  have h₁ : N.path (T ∪ A) N.root u := ht.mono Set.subset_union_left
  have h₂ : N.path (T ∪ A) u v := h.bound fun _ hi _ => Or.inr hi
  exact (hv _ (h₁.trans h₂)).resolve_left hn

theorem visible_avoid (H : N.normal) (hv : N.visible p x)
    (h : N.reaches p x) (closed : ∀ i ∈ S, N.path S N.root i)
    (hp : p ∉ S) : N.path Sᶜ p x := by
  apply h.bound
  intro i hi hx hiS
  have h₁ := closed i hiS
  have h₂ : N.path (S ∪ {v | i ≠ p ∧ N.reaches i v}) i x := by
    refine hx.bound fun v hv _ => Or.inr ⟨?_,hv⟩
    exact fun e => hp (e ▸ hiS)
  rcases hv _ ((h₁.mono Set.subset_union_left).trans h₂) with u|⟨ne,hu⟩
  · exact hp u
  exact ne (hu.antisymm H hi)

theorem enter_branch (e : N.edge u p) (hp : ¬ N.retic p)
    (tl : N.tree p l) (h : N.path S w l) (hu : u ∉ S) : N.reaches p w := by
  rcases tl.split h with h₁|h₁
  · by_cases he : w = p
    · exact he ▸ reaches.refl _ _
    obtain ⟨v,hv,hₖ⟩ := h₁.back he
    exact (hu ((parent_eq hp hₖ e) ▸ hv.last)).elim
  exact h₁.reach

theorem avoid_sibling (H : N.normal) (h : N.pair w p q)
    (hp : ¬ N.retic p) (hq : ¬ N.retic q) (tl : N.tree q l) : ¬ N.reaches p l := by
  intro h₁
  rcases tl.split h₁ with hq'|hq'
  · obtain ⟨v,hv,e⟩ := hq'.back h.ne
    exact no_back H h.left ((parent_eq hq e h.right) ▸ hv.reach)
  · obtain ⟨v,hv,e⟩ := path.back hq'.reach h.ne.symm
    exact no_back H h.right ((parent_eq hp e h.left) ▸ hv.reach)

end Proof
end Net
end ComparableLadder
