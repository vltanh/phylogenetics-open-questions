module

public import TreeThresholds.Distance
public import TreeThresholds.HornDefs

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

variable {X : Type*} {d : X → X → ℕ} {e : Thresholds X} {h t : ℕ}
    {p q : Label X} {x y z : X}

variable [Fintype X] [DecidableEq X] {T : RankedTree X} {c a b : Finset X}

lemma nest (ha : a ∈ T.clusters) (hb : b ∈ T.clusters) (hx : x ∈ a) (hy : x ∈ b)
    (hr : T.rank a ≤ T.rank b) : a ⊆ b := by
  rcases T.laminar a ha b hb with k|k|k
  · exact k
  · by_contra hn
    exact hr.not_gt (T.rankStrictlyIncreases b hb a ha ⟨k,hn⟩)
  exact (disjoint_left.mp k hx hy).elim

lemma rank_mono (ha : a ∈ T.clusters) (hb : b ∈ T.clusters) (hab : a ⊆ b) :
    T.rank a ≤ T.rank b := by
  by_cases hba : b ⊆ a
  · rw [Subset.antisymm hab hba]
  exact (T.rankStrictlyIncreases _ ha _ hb ⟨hab,hba⟩).le

lemma from_tree (T : RankedTree X) : ∃ d, Encodes T d := by
  classical
  have ex (x y : X) : ∃ n, ∃ c ∈ T.clusters, x ∈ c ∧ y ∈ c ∧ T.rank c ≤ n :=
    ⟨T.rank univ,univ,T.hasRoot,mem_univ _,mem_univ _,le_rfl⟩
  refine ⟨fun x y => Nat.find (ex x y),?_⟩
  intro x y t
  constructor
  · intro h
    obtain ⟨c,hc,hx,hy,k⟩ := Nat.find_spec (ex x y)
    exact ⟨c,hc,hx,hy,k.trans h⟩
  exact fun h => Nat.find_min' (ex x y) h

namespace Encodes

lemma step (k : Encodes T d) (hc : c ∈ T.clusters) (hx : x ∈ c) (hy : y ∈ c) :
    d x y ≤ T.rank c := (k _ _ _).mpr ⟨c,hc,hx,hy,le_rfl⟩

lemma join (k : Encodes T d) (hc : c ∈ T.clusters) (hx : x ∈ c) (h : d x y ≤ T.rank c) :
    y ∈ c := by
  obtain ⟨a,ha,hx',hy,hr⟩ := (k _ _ _).mp h
  exact nest ha hc hx' hx hr hy

lemma ultra (k : Encodes T d) (ht : T.rank univ ≤ h) : Ultrametric d h := by
  have diag (x : X) := T.singletonLeaf x
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    exact Nat.eq_zero_of_le_zero ((k _ _ _).mpr
      ⟨{x},(diag x).1,mem_singleton_self _,mem_singleton_self _,(diag x).2.le⟩)
  · have flip (x y : X) : d x y ≤ d y x := by
      obtain ⟨a,ha,hy,hx,hr⟩ := (k y x _).mp le_rfl
      exact (k.step ha hx hy).trans hr
    exact fun x y => le_antisymm (flip x y) (flip y x)
  · intro x y hne
    refine ⟨?_,(k.step T.hasRoot (mem_univ x) (mem_univ y)).trans ht⟩
    by_contra! he
    exact hne (mem_singleton.mp (k.join (diag x).1 (mem_singleton_self x)
      (he.trans (diag x).2.ge))).symm
  intro x y z
  have f := (k x y _).mp (le_max_left (d x y) (d y z))
  have g := (k y z _).mp (le_max_right (d x y) (d y z))
  obtain ⟨a,ha,hx,hy,hra⟩ := f
  obtain ⟨b,hb,hy',hz,hrb⟩ := g
  rcases T.laminar a ha b hb with s|s|s
  · exact (k.step hb (s hx) hz).trans hrb
  · exact (k.step ha hx (s hz)).trans hra
  exact (disjoint_left.mp s hy hy').elim

lemma lca (k : Encodes T d) (p : Label X) :
    ∃ c, LeastCluster T p c ∧ T.rank c = DistanceOfLabel d p := by
  obtain ⟨x,hx,y,hy,e⟩ := diameter_attained d p
  obtain ⟨c,hc,hx',hy',hr⟩ := (k x y _).mp e.ge
  have rc := le_antisymm hr (e.le.trans (k.step hc hx' hy'))
  have hp : p.val ⊆ c := fun z hz => k.join hc hx' ((pairs_le d hx hz).trans rc.ge)
  refine ⟨c,⟨hc,hp,?_⟩,rc⟩
  intro a ha hpa
  exact nest hc ha hx' (hpa hx) (rc.le.trans (e.le.trans (k.step ha (hpa hx) (hpa hy))))

lemma weak (k : Encodes T d) : WeakTree T p q ↔ WeakDistance d p q := by
  obtain ⟨a,ha,ea⟩ := k.lca p
  obtain ⟨b,hb,eb⟩ := k.lca q
  constructor
  · rintro ⟨u,v,hu,hv,huv⟩
    have sub := Subset.trans (ha.2.2 _ hu.1 hu.2.1) (huv.trans (hv.2.2 _ hb.1 hb.2.1))
    refine ⟨ea.ge.trans ((rank_mono ha.1 hb.1 sub).trans eb.le),?_⟩
    exact fun _ hx _ hy => (k.step hb.1 (sub (ha.2.1 hx)) (hb.2.1 hy)).trans eb.le
  intro h
  obtain ⟨y,hy⟩ := card_pos.mp q.property.1
  refine ⟨a,b,ha,hb,ha.2.2 _ hb.1 ?_⟩
  intro x hx
  have sym := (k.ultra le_rfl).2.1 y x
  exact k.join hb.1 (hb.2.1 hy) (sym.le.trans ((h.2 _ hx _ hy).trans eb.ge))

end Encodes

open Encodes

/-- `lem:distance` A hierarchy and its ultrametric give the same label tests. -/
theorem lca_comparisons (T : RankedTree X) (d : X → X → ℕ) (i : Input X)
    (k : Encodes T d) : SatisfiesTree i T ↔ SatisfiesDistance i d := by
  have hd := k.ultra le_rfl
  unfold SatisfiesTree SatisfiesDistance
  simp only [k.weak]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · constructor
    · intro a p q r
      obtain ⟨h,hret⟩ := a _ _ r
      have w := (rev_weak hd h).symm.trans hret
      exact ⟨h,w.mpr,fun k => lt_of_le_of_ne h.1 (mt w.mp k)⟩
    intro a p q r
    obtain ⟨h,hret,hstr⟩ := a _ _ r
    refine ⟨h,(rev_weak hd h).trans ⟨?_,hret⟩⟩
    exact fun he => by_contra fun k => (hstr k).ne he
  constructor
  · intro a p q r x hx y hy
    obtain ⟨hl,hr⟩ := a _ _ r
    exact lt_of_not_ge fun h => ((comparable_cross hd hx hy).mpr h).elim hl hr
  intro a p q r
  obtain ⟨x,hx⟩ := card_pos.mp p.property.1
  obtain ⟨y,hy⟩ := card_pos.mp q.property.1
  have k := mt (comparable_cross hd hx hy).mp (a _ _ r _ hx _ hy).not_ge
  exact ⟨fun h => k (.inl h),fun h => k (.inr h)⟩


end TreeThresholdsDraft.Proof
