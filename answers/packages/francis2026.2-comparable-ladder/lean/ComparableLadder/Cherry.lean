module

public import ComparableLadder.Genuine
public import ComparableLadder.Ladder
public import ComparableLadder.CherryDefs

@[expose] public section

namespace ComparableLadder

namespace Net
open Proof
open scoped Classical

variable {N : Net} {S T : Set ℕ} {u v w t p q r x y z a b c d l : ℕ}

theorem has_parent (H : N.normal) (ha : a ∈ N.X) (hb : b ∈ N.X) (hne : a ≠ b) :
    ∃ p, N.edge p a := by
  apply rooted_parent (H.leaves _ ha)
  intro h
  exact hne ((h ▸ H.leaves _ hb : N.reaches a b).leaf H ha)

theorem visible_chain (H : N.normal) (hx : x ∈ N.X) (hp : N.visible p x)
    (hq : N.visible q x) : N.reaches p q ∨ N.reaches q p := by
  obtain ⟨h,k⟩ := touch (H.leaves _ hx) hp
  exact (hq {i | N.reaches i p ∨ N.reaches p i}
    ((h.bound fun _ _ e => Or.inl e.reach).trans (k.bound fun _ e _ => Or.inr e.reach))).symm

theorem clear_ancestor (H : N.normal) (hp : N.Clear p)
    (he : N.zone p = N.zone q) (hr : N.reaches p q) : p = q := by
  by_contra hn
  obtain ⟨v,hv,ht⟩ := path.first hr hn
  obtain ⟨u,e⟩ := H.binary hv hp.1
  obtain ⟨x,hx,htree,hno⟩ := e.symm.left_leaf H (hp.2 u e.right)
  have hh : x ∈ N.zone p := zone_iff.mpr ⟨hx,dominates H htree⟩
  rw [he] at hh
  exact hno (ht.reach.trans (visible_reach H hx (zone_iff.mp hh).2))

theorem unique_head (N : Net) (H : N.normal) (p q : ℕ)
    (hp : N.Clear p) (hq : N.Clear q) (hv : (N.zone p).Nonempty)
    (he : N.zone p = N.zone q) : p = q := by
  obtain ⟨x,hx⟩ := hv
  obtain ⟨hx',hxp⟩ := zone_iff.mp hx
  rw [he] at hx
  rcases visible_chain H hx' hxp (zone_iff.mp hx).2 with h|h
  · exact clear_ancestor H hp he h
  exact (clear_ancestor H hq he.symm h).symm

theorem clean_head (N : Net) (H : N.normal) (b r p q d : ℕ) (F : N.Fork b r p q)
    (G : N.pair p d r) : N.Clear d := by
  exact ⟨H.child G F.isRetic,fun _ e => F.no_lower H G e⟩

theorem oriented_iff (N : Net) (H : N.normal) (a b : ℕ) (W : Finset ℕ) :
    N.Oriented a b W ↔ Candidate N.X N.displays a b W := by
  refine ⟨genuine _ H _ _ _,fun h => ?_⟩
  obtain ⟨r,e⟩ := has_parent H h.right h.left h.ne.symm
  exact recognized _ H a b W h r e (parent_is_retic N H a b W h r e)

theorem no_fork (H : N.normal) (F : N.Fork b r p q) (ha : a ∈ N.X)
    (hn : a ≠ b) (hk : ∀ x ∈ N.X, x ≠ a → x ≠ b → ¬ N.displays b x a) : False := by
  have vis (u v : ℕ) (h : N.Fork b r u v) : N.visible u a := by
    by_contra ho
    obtain ⟨d,l,D⟩ := h.side H
    have he : l ≠ a := fun he => ho (he ▸ dominates H (D.track H))
    exact hk l D.member he (D.neq H)
      (h.zone_split H (dominates H (D.track H)) D.member ho ha hn)
  exact (visible_chain H ha (vis p q F) (vis q p F.flip)).elim
    (H.incomparable F.left F.right F.ne) (H.incomparable F.right F.left F.ne.symm)

theorem forced_common (H : N.normal) (ha : a ∈ N.X) (hb : b ∈ N.X) (hn : a ≠ b)
    (hk : ∀ x ∈ N.X, x ≠ a → x ≠ b → ¬ N.displays b x a)
    (epa : N.edge p a) (eqb : N.edge q b) : N.reaches q p := by
  have ht : ¬ N.retic q := by
    rintro ⟨u,v,eu,ev,ne⟩
    exact no_fork H ⟨hb,eqb,eu,ev,ne⟩ ha hn hk
  obtain ⟨v,e⟩ := H.binary eqb ht
  obtain ⟨x,hx,kt⟩ := H.visible ((H.rooted e.right).thenEdge e.right)
  have hq : N.reaches q a := by
    by_contra ho
    have hr := (edge_path e.right).trans kt.reach
    have he : x ≠ a := fun he => ho (he ▸ hr)
    have he' : x ≠ b := fun he => e.symm.left_excluded H tree.refl (he ▸ kt.reach)
    exact hk x hx he he' (joint H ha (edge_path eqb) hr ho)
  obtain ⟨u,hu,f⟩ := path.back hq (fun he => H.terminal ha (he ▸ eqb : N.edge a b))
  exact (parent_eq (H.noLeafRetic a ha) f epa) ▸ hu

theorem ordinary_iff (N : Net) (H : N.normal) (a b : ℕ) :
    N.Ordinary a b ↔ CleanPair N.X N.displays a b := by
  constructor
  · rintro ⟨ha,hb,hn,p,ea,eb⟩
    refine ⟨ha,hb,hn,?_⟩
    intro x _ na nb
    constructor
    · rintro ⟨w,S,h₀,h₁,h₂⟩
      exact (avoid_twin H ea ha na h₁ h₂).last
        (h₀.forced H eb (H.noLeafRetic b hb)).last
    rintro ⟨w,S,h₀,h₁,h₂⟩
    exact (avoid_twin H eb hb nb h₁ h₂).last
      (h₀.forced H ea (H.noLeafRetic a ha)).last
  rintro ⟨ha,hb,hn,hclean⟩
  obtain ⟨p,ep⟩ := has_parent H ha hb hn
  obtain ⟨q,eq⟩ := has_parent H hb ha hn.symm
  have hq := forced_common H ha hb hn (fun x hx na nb => (hclean x hx na nb).2) ep eq
  have hp := forced_common H hb ha hn.symm (fun x hx nb na => (hclean x hx na nb).1) eq ep
  exact ⟨ha,hb,hn,p,ep,(hq.antisymm H hp) ▸ eq⟩
end Net
end ComparableLadder
