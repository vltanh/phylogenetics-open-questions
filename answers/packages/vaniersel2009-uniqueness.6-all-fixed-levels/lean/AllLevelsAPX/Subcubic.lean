module

public import AllLevelsAPX.Projection

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

namespace Instance

variable {G : Instance} {v u w : ℕ} {C : Finset ℕ}

theorem best (G : Instance) : ∃ C, G.Covers C ∧ C.card = G.cost := by
  have cov : G.Covers (range G.n) :=
    ⟨Subset.refl _,fun e he => Or.inl (mem_range.mpr (G.bounded e he).1)⟩
  exact Nat.sInf_mem (s := {c | ∃ C, G.Covers C ∧ C.card = c}) ⟨_,_,cov,rfl⟩

theorem cost_le (cov : G.Covers C) : G.cost ≤ C.card :=
  Nat.sInf_le (s := {c | ∃ C, G.Covers C ∧ C.card = c}) ⟨C,cov,rfl⟩

theorem port_lt (edge : (v,u) ∈ G.A) : G.port v u < 3 := by
  apply lt_of_lt_of_le _ (G.degree v)
  apply card_lt_card
  refine ⟨fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩,?_⟩
  intro sub
  exact lt_irrefl u (mem_filter.mp (sub (mem_filter.mpr ⟨edge,rfl⟩))).2.2

theorem ports (edge : (v,u) ∈ G.A) : G.port v u < 3 ∧ G.port u v < 3 :=
  ⟨port_lt edge,port_lt (G.symmetric _ edge)⟩

theorem strict (edge : (v,u) ∈ G.A) (lt : u < w) : G.port v u < G.port v w := by
  apply card_lt_card
  refine ⟨?_,fun sub => (lt_irrefl u)
    (mem_filter.mp (sub (mem_filter.mpr ⟨edge,rfl,lt⟩))).2.2⟩
  intro e h
  obtain ⟨e',eq,le⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨e',eq,le.trans lt⟩

theorem distinct (edge : (v,u) ∈ G.A) (other : (v,w) ∈ G.A)
    (eq : G.port v u = G.port v w) : u = w := by
  rcases lt_trichotomy u w with l|h|l
  · exact ((strict edge l).ne eq).elim
  · exact h
  · exact ((strict other l).ne eq.symm).elim

theorem cross_disjoint (G : Instance) {t : ℕ} :
    ((G.A.image G.cross).filter (fun e => e.1 = t ∨ e.2 = t)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨a',p⟩ := mem_filter.mp ha
  obtain ⟨b',q⟩ := mem_filter.mp hb
  obtain ⟨⟨v,u⟩,e,rfl⟩ := mem_image.mp a'
  obtain ⟨⟨x,y⟩,f,rfl⟩ := mem_image.mp b'
  obtain ⟨vu,uv⟩ := ports e
  obtain ⟨xy,yx⟩ := ports f
  simp only [cross] at p q
  congr 1
  rcases p with p|p <;> rcases q with q|q
  · have : v=x := by omega
    subst x
    rw [distinct e f (by omega)]
  · omega
  · omega
  · have : u=y := by omega
    subst y
    rw [distinct (v := u) (u := v) (w := x) (G.symmetric _ e) (G.symmetric _ f) (by omega)]

theorem chain_degree (G : Instance) (t : ℕ) :
    (G.chainEdges.filter (fun e => e.1 = t ∨ e.2 = t)).card ≤ 2 := by
  have incl : G.chainEdges.filter (fun e => e.1 = t ∨ e.2 = t) ⊆ {(t,t+1),(t-1,t)} := by
    intro a ha
    obtain ⟨a',p⟩ := mem_filter.mp ha
    obtain ⟨e,_,rfl⟩ := mem_image.mp a'
    simp only [mem_insert,mem_singleton,Prod.mk.injEq]
    dsimp at p
    omega
  exact (card_le_card incl).trans (by simp)

theorem source_degree (G : Instance) (t : ℕ) : sourceDegree G.source t ≤ 3 := by
  have nd : G.source.A.Nodup := Finset.nodup_toList _
  unfold sourceDegree
  rw [← List.toFinset_card_of_nodup (nd.filter _),List.toFinset_filter]
  simp only [source,toList_toFinset,decide_eq_true_eq,filter_union]
  apply (card_union_le ..).trans
  exact Nat.add_le_add (chain_degree G t) (cross_disjoint G)

theorem chain_mem (G : Instance) {j : ℕ} (hv : v < G.n) (hj : j < 5) :
    (6*v+j,6*v+j+1) ∈ G.source.A.toFinset := by
  rw [source,toList_toFinset]
  exact mem_union_left _ (mem_image.mpr ⟨(v,j),
    mem_product.mpr ⟨mem_range.mpr hv,mem_range.mpr hj⟩,rfl⟩)

theorem source_valid (G : Instance) : G.source.valid := by
  have nd : G.source.A.Nodup := Finset.nodup_toList _
  refine ⟨?_,nd,?_⟩
  · have h := chain_mem G G.positive (by decide : 0 < 5)
    intro eq
    rw [eq] at h; contradiction
  · intro a ha
    have h := List.mem_toFinset.mpr ha
    rw [source,toList_toFinset] at h
    change a.1 < 6*G.n ∧ a.2 < 6*G.n ∧ a.1 ≠ a.2
    rcases mem_union.mp h with h|h
    · obtain ⟨⟨v,i⟩,mem,rfl⟩ := mem_image.mp h
      have vn : v < G.n := mem_range.mp (mem_product.mp mem).1
      have is : i < 5 := mem_range.mp (mem_product.mp mem).2
      dsimp;omega
    · obtain ⟨⟨v,u⟩,e,rfl⟩ := mem_image.mp h
      obtain ⟨vu,uv⟩ := ports e
      have ends := G.bounded _ e
      dsimp [cross] at ends ⊢
      omega

end Instance

end AllLevelsAPX
