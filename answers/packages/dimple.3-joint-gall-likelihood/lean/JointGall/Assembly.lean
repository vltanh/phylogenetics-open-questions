module

public import JointGall.NetworkDefs

set_option autoImplicit false

@[expose] public section

namespace JointGallProof

open JointGallDraft
open Finset

lemma full_slots {V : Type*} [Fintype V] [DecidableEq V]
    (parents : V → Finset V) (rank : V → ℕ)
    (bound : ∀ v, rank v < Fintype.card V) (u : V) :
    usedSlots parents rank (Fintype.card V) u = #{v | u ∈ parents v} := by
  simp [usedSlots,bound]

theorem assembly_exact {V : Type*} [Fintype V] [DecidableEq V]
    (incoming outgoing : V → ℕ) (parents : V → Finset V) :
    directedNetwork incoming outgoing parents ↔
      ∃ rank : V → ℕ, assembly incoming outgoing parents rank := by
  constructor
  · rintro ⟨cin,cout,h,hlt⟩
    let low := fun v => univ.filter fun u => h u < h v
    let rank := fun v => (low v).card
    have bound (v) : rank v < Fintype.card V := by
      rw [← card_univ]
      apply card_lt_card
      exact (ssubset_iff_of_subset (subset_univ _)).mpr ⟨v,mem_univ _,by simp [low]⟩
    refine ⟨rank, fun v => ⟨bound v,cin v,?_⟩,?_,?_⟩
    · intro u hu
      have huv := hlt v u hu
      have sub : low u ⊆ low v := by
        intro w hw
        exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hw).2 huv⟩
      exact card_lt_card ((ssubset_iff_of_subset sub).mpr
        ⟨u,mem_filter.mpr ⟨mem_univ _,huv⟩,by simp [low]⟩)
    · intro k u
      rw [← cout u]
      apply card_le_card
      intro v hv
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.2⟩
    · exact fun u => (full_slots parents rank bound u).trans (cout u)
  · rintro ⟨rank,h,_,done⟩
    exact ⟨fun v => (h v).2.1, fun u =>
      (full_slots parents rank (fun v => (h v).1) u).symm.trans (done u),
      rank, fun v => (h v).2.2⟩

theorem finite_network_optimum {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    (incoming outgoing : V → ℕ)
    (allowed : (V → Finset V) → P → Prop) (score : (V → Finset V) → P → ℝ)
    (feasible : ∃ A p, directedNetwork incoming outgoing A ∧ allowed A p) :
    ∃ A p rank, assembly incoming outgoing A rank ∧ allowed A p ∧
      ∀ B q, directedNetwork incoming outgoing B → allowed B q → score B q ≤ score A p := by
  classical
  let S := univ.filter fun d : (V → Finset V) × P =>
    directedNetwork incoming outgoing d.1 ∧ allowed d.1 d.2
  obtain ⟨B,q,hb,hq⟩ := feasible
  obtain ⟨⟨A,p⟩,ha,top⟩ := exists_max_image S (fun d => score d.1 d.2)
    ⟨(B,q),mem_filter.mpr ⟨mem_univ _,hb,hq⟩⟩
  obtain ⟨net,w⟩ := (mem_filter.mp ha).2
  obtain ⟨rank,r⟩ := (assembly_exact _ _ _).mp net
  exact ⟨A,p,rank,r,w,fun C t hc ht => top (C,t) (mem_filter.mpr ⟨mem_univ _,hc,ht⟩)⟩

theorem switching_backbone {V : Type*} [Fintype V] [DecidableEq V]
    (incoming outgoing : V → ℕ) (parents : V → Finset V) (root : V)
    (net : directedNetwork incoming outgoing parents)
    (positive : ∀ v, v ≠ root → 0 < incoming v) :
    (∃ select : V → V, ∀ v, v ≠ root → select v ∈ parents v) ∧
    ∀ select : V → V, (∀ v, v ≠ root → select v ∈ parents v) →
      ∀ v, Relation.ReflTransGen (fun u w => w ≠ root ∧ select w = u) root v := by
  obtain ⟨cin,_,h,below⟩ := net
  constructor
  · have each (v : V) : ∃ u, v ≠ root → u ∈ parents v := by
      by_cases hv : v = root
      · exact ⟨v,fun ne => (ne hv).elim⟩
      obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (parents v).card by rw [cin]; exact positive v hv)
      exact ⟨u, fun _ => hu⟩
    exact Classical.axiomOfChoice each
  · intro select ok v
    induction v using (measure h).wf.induction with
    | h v ih =>
      by_cases hv : v = root
      · subst v
        exact .refl
      exact .tail (ih (select v) (below _ _ (ok v hv))) ⟨hv,rfl⟩

end JointGallProof
