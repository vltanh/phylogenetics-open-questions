module

public import CoupledClusters.Assembly

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

variable {P : Profile} {K : Template} {t : Row} {C D : Finset ℕ}
variable {i j k c d x : ℕ} {a b z : V} {U S B : Finset V} {F G : Family}
variable {N : Graph} {X : Finset ℕ} {A : Finset Arc} {u v w z : V}

lemma clades_laminar (n : net N X) (s : switching N A)
    (h : C ∈ clades N A X) (g : D ∈ clades N A X) : Laminar C D := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_filter.mp h).1
  obtain ⟨b,_,rfl⟩ := mem_image.mp (mem_filter.mp g).1
  rcases disjoint_or_nonempty_inter (desc A X a) (desc A X b) with d|⟨x,hx⟩
  · exact Or.inl d
  obtain ⟨p,q⟩ := mem_inter.mp hx
  exact Or.inr ((comparable n s (mem_desc.mp p).2 (mem_desc.mp q).2).imp along along)

lemma good_display (n : net N P.taxa) (x : P.taxa.Nonempty) (r : P.rows.Nonempty)
    (d : ∀ t ∈ P.rows, Displays N P.taxa t) : good P := by
  refine ⟨x,r,?_⟩
  intro t ht
  obtain ⟨A,s,h⟩ := d t ht
  refine ⟨?_,fun _ hc _ hd => clades_laminar n s (h hc) (h hd)⟩
  intro C hc
  obtain ⟨m,p,q⟩ := mem_filter.mp (h hc)
  obtain ⟨v,_,rfl⟩ := mem_image.mp m
  exact ⟨sub_desc _ _ _,p,q⟩

lemma packed_display (h : ∀ t ∈ (packed P).rows, Displays N P.taxa t) :
    ∀ t ∈ P.rows, Displays N P.taxa t := by
  intro t ht
  by_cases m : ∀ u ∈ anchors P, ¬ t ⊆ u
  · have sub : t ⊆ (residual P).biUnion id := fun _ hc =>
      mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨ht,m⟩,hc⟩
    exact monotone_display sub (h _ (mem_insert_self _ _))
  obtain ⟨u,hu⟩ := not_forall.mp m
  obtain ⟨k,g⟩ := not_imp.mp hu
  exact monotone_display (Classical.byContradiction g) (h _ (mem_insert_of_mem k))

/-- `thm:pack` Merging rows uncovered by anchors preserves every smaller feasible budget. -/
theorem Proof.packing {P : Profile} {k r : ℕ} (hp : good P)
    (near : 2 ^ k - 1 ≤ (anchors P).card) (le : r ≤ k) :
    Feasible P r ↔ (anchors P).card ≤ 2 ^ k ∧ good (packed P) ∧ Feasible (packed P) r := by
  have below : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) le
  constructor
  · intro h
    obtain ⟨N,T,n,c,d,matchAll,sw⟩ := Proof.residual_common_switching h
      ((Nat.sub_le_sub_right below 1).trans near)
    have sub : (residual P).biUnion id ⊆ T := by
      apply biUnion_subset.mpr
      intro t m
      exact matchAll t (mem_filter.mp m).1 (mem_filter.mp m).2
    have display : ∀ t ∈ (packed P).rows, Displays N P.taxa t := by
      intro t ht
      rcases mem_insert.mp ht with rfl|m
      · apply monotone_display sub
        rcases sw with rfl|m
        · obtain ⟨t,ht⟩ := hp.2.1
          exact monotone_display (empty_subset _) (d _ ht)
        obtain ⟨A,ma,rfl⟩ := mem_image.mp m
        exact ⟨A,(mem_filter.mp ma).2,Subset.rfl⟩
      exact d t (mem_filter.mp m).1
    exact ⟨(Proof.anchor_cap hp h).trans below,good_display n hp.1
      ⟨_,mem_insert_self _ _⟩ display,N,n,c,display⟩
  rintro ⟨_,_,N,n,c,d⟩
  exact ⟨N,n,c,packed_display d⟩

lemma anchors_grow {u : Row} (m : u ∈ options P t) (ht : t ∈ residual P) :
    (anchors (completed P u)).card = (anchors P).card + 1 := by
  obtain ⟨_,sub,c,_⟩ := mem_filter.mp m
  have no : u ∉ anchors P := fun h => (mem_filter.mp ht).2 u h sub
  change ((insert u P.rows).filter (fun v => v.card = P.taxa.card - 2)).card = _
  rw [filter_insert,ite_eq_left c]
  exact card_insert_of_notMem no

/-- `thm:extend` Completing a pivot branches over exactly its binary refinements. -/
theorem Proof.complete_row {P : Profile} {t : Row} {r : ℕ} (hp : good P) (m : t ∈ P.rows) :
    Feasible P r ↔ ∃ u ∈ options P t, Feasible (completed P u) r := by
  constructor
  · rintro ⟨N,n,c,d⟩
    obtain ⟨A,s,m⟩ := d t m
    let u := clades N A P.taxa
    have sub : u ⊆ P.taxa.powerset := by
      intro C h
      obtain ⟨v,_,rfl⟩ := mem_image.mp (mem_filter.mp h).1
      exact mem_powerset.mpr (sub_desc _ _ _)
    have display : ∀ w ∈ (completed P u).rows, Displays N P.taxa w := by
      intro w h
      rcases mem_insert.mp h with rfl|k
      · exact ⟨A,s,Subset.rfl⟩
      exact d _ k
    exact ⟨u,mem_filter.mpr ⟨mem_powerset.mpr sub,m,Proof.clade_card n s,
      good_display n hp.1 ⟨_,mem_insert_self _ _⟩ display⟩,N,n,c,display⟩
  rintro ⟨u,_,N,n,c,d⟩
  exact ⟨N,n,c,fun t ht => d t (mem_insert_of_mem ht)⟩

lemma next_forces {u : Row} {R : Finset Row} (h : forces P R k) :
    forces (completed P u) R k := by
  intro A m cover
  refine h A ?_ cover
  intro t ht
  obtain ⟨c,x,_,g⟩ := m t ht
  refine ⟨c,x,⟨t,mem_insert_self _ _⟩,?_⟩
  intro v hv
  rcases mem_insert.mp hv with e|m
  · exact g _ (mem_insert.mpr (Or.inl e))
  exact g _ (mem_insert_of_mem (mem_insert_of_mem m))

lemma unfilled {R : Finset Row} (hp : good P) (sub : R ⊆ P.rows) (h : forces P R k)
    (small : ¬ 2 ^ k - 1 ≤ (anchors P).card) : ∃ t ∈ R, t ∈ residual P := by
  by_contra no
  apply small
  refine h (anchors P) ?_ ?_
  · intro u hu
    obtain ⟨m,c⟩ := mem_filter.mp hu
    exact ⟨c,by simpa [completed,insert_eq_of_mem m] using hp⟩
  intro t ht
  by_contra none
  exact no ⟨t,ht,mem_filter.mpr ⟨sub ht,fun u hu m => none ⟨u,hu,m⟩⟩⟩

/-- `thm:branch` Under a binary-cover lower bound, completion and packing decide feasibility. -/
theorem Proof.advance_iff {P : Profile} {k r n : ℕ} {R : Finset Row} (hp : good P)
    (sub : R ⊆ P.rows) (h : forces P R k) (le : r ≤ k)
    (fuel : 2 ^ k - 1 ≤ (anchors P).card + n) :
    Feasible P r ↔ advance R k r n P := by
  induction n generalizing P with
  | zero =>
    rw [Nat.add_zero] at fuel
    rw [advance,and_iff_right fuel]
    exact Proof.packing hp fuel le
  | succ n ih =>
    rw [advance]
    split
    next near => exact Proof.packing hp near le
    next small =>
      have step {t u} (ht : t ∈ residual P) (m : u ∈ options P t) :
          Feasible (completed P u) r ↔ advance R k r n (completed P u) := by
        apply ih (mem_filter.mp m).2.2.2 (sub.trans (subset_insert u _)) (next_forces h)
        rw [anchors_grow m ht]
        omega
      constructor
      · intro hs
        obtain ⟨t,ht,m⟩ := unfilled hp sub h small
        obtain ⟨u,x,y⟩ := (Proof.complete_row hp (sub ht)).mp hs
        exact ⟨t,ht,m,u,x,(step m x).mp y⟩
      rintro ⟨t,ht,m,u,x,y⟩
      exact (Proof.complete_row hp (sub ht)).mpr ⟨u,x,(step m x).mpr y⟩

end
end CoupledClustersChallenge
