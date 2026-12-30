module

public import AllLevelsAPX.Subcubic

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

namespace Instance
variable {G : Instance} {C : Finset ℕ} {u v j : ℕ} {r : ℕ → ℕ}

theorem source_size (G : Instance) : G.source.A.length = 5*G.n + G.A.card := by
  have sep : Disjoint G.chainEdges (G.A.image G.cross) := by
    refine disjoint_left.mpr ?_
    intro a h c
    obtain ⟨⟨v,j⟩,p,rfl⟩ := mem_image.mp h
    obtain ⟨⟨x,y⟩,e,eq⟩ := mem_image.mp c
    have small : j < 5 := mem_range.mp (mem_product.mp p).2
    have diff : x ≠ y := (G.bounded _ e).2.2
    obtain ⟨xy,yx⟩ := ports e
    simp only [cross,Prod.mk.injEq] at eq
    omega
  simp only [source,length_toList]
  rw [card_union_of_disjoint sep,chainEdges,card_image_of_injOn,card_image_of_injOn]
  · simp [Nat.mul_comm]
  · rintro ⟨a,b⟩ e ⟨c,d⟩ g eq
    obtain ⟨ab,ba⟩ := ports (G := G) e
    obtain ⟨cd,dc⟩ := ports (G := G) g
    simp only [cross,Prod.mk.injEq] at eq ⊢
    omega
  · rintro ⟨v,i⟩ hv ⟨u,j⟩ hu eq
    have i5 : i < 5 := mem_range.mp (mem_product.mp hv).2
    have j5 : j < 5 := mem_range.mp (mem_product.mp hu).2
    simp only [Prod.mk.injEq] at eq ⊢
    omega

theorem edge_bound (cover : G.Covers C) : G.A.card ≤ 6*C.card ∧ G.n ≤ 4*C.card := by
  let F := G.A.filter fun e => e.1 ∈ C
  have small : F.card ≤ C.card*3 := by
    change (G.A.filter fun e => e.1 ∈ C).card ≤ _
    rw [← sum_card_fiberwise_eq_card_filter G.A C Prod.fst]
    exact (sum_le_sum (fun v (_ : v ∈ C) => G.degree v)).trans (by simp)
  have sub : G.A ⊆ F ∪ F.image Prod.swap := by
    intro e he
    rcases cover.2 e he with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨he,h⟩)
    · exact mem_union_right _ (mem_image.mpr
        ⟨e.swap,mem_filter.mpr ⟨G.symmetric _ he,h⟩,Prod.swap_swap _⟩)
  have total := (card_le_card sub).trans (card_union_le ..)
  have bound : (F.image Prod.swap).card ≤ F.card := card_image_le
  have nsub : range G.n ⊆ C ∪ F.image Prod.snd := by
    intro v hv
    obtain ⟨u,e⟩ := G.supported v (mem_range.mp hv)
    rcases cover.2 _ e with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_image.mpr
        ⟨(u,v),mem_filter.mpr ⟨G.symmetric _ e,h⟩,rfl⟩)
  have nsize := (card_le_card nsub).trans (card_union_le ..)
  rw [card_range] at nsize
  have img : (F.image Prod.snd).card ≤ F.card := card_image_le
  omega

theorem cover_bound (G : Instance) : G.source.A.length ≤ 26*G.cost := by
  obtain ⟨C,cov,eq⟩ := G.best
  have := source_size G
  have := edge_bound cov
  omega

theorem split_sum (D : Digraph) (ok : D.valid) (r : ℕ → ℕ) :
    forward D r + (losses D r).card = D.A.length := by
  unfold forward losses
  rw [← List.toFinset_card_of_nodup (ok.2.1.filter _),List.toFinset_filter]
  simp only [decide_eq_true_eq,card_filter_add_card_filter_not,List.toFinset_card_of_nodup ok.2.1]

theorem intact (out : v ∉ G.extract r) (edge : (u,j) ∈ G.source.A.toFinset) (atv : u / 6 = v) :
    r u < r j := by
  by_contra no
  exact out (mem_image.mpr ⟨(u,j),mem_filter.mpr ⟨edge,no⟩,atv⟩)

theorem ordered_lane (edge : (v,u) ∈ G.A) (out : v ∉ G.extract r) :
    r (6*v+G.port v u) < r (6*v+(5-G.port v u)) := by
  have hv : v < G.n := (G.bounded _ edge).1
  have forward (a : ℕ) (ha : a < 5) :=
    intact out (chain_mem G hv ha) (by omega)
  have h0 := forward 0 (by decide)
  have h1 := forward 1 (by decide)
  have h2 := forward 2 (by decide)
  have h3 := forward 3 (by decide)
  have h4 := forward 4 (by decide)
  have low := port_lt edge
  interval_cases G.port v u
  · exact h0.trans (h1.trans (h2.trans (h3.trans h4)))
  · exact h1.trans (h2.trans h3)
  · exact h2

theorem ordered_cross (edge : (v,u) ∈ G.A) (out : v ∉ G.extract r) :
    r (6*v+(5-G.port v u)) < r (6*u+G.port u v) := by
  apply intact out
  · rw [source,toList_toFinset]
    exact mem_union_right _ (mem_image_of_mem _ edge)
  · omega

theorem decode (G : Instance) (r : ℕ → ℕ) : G.Covers (G.extract r) ∧
    (G.extract r).card ≤ (losses G.source r).card := by
  refine ⟨⟨?_,?_⟩,card_image_le⟩
  · intro v hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    have lo : e.1 < 6*G.n := (G.source_valid.2.2 e
      (List.mem_toFinset.mp (mem_filter.mp he).1)).1
    rw [mem_range];omega
  · rintro ⟨v,u⟩ e
    change v ∈ G.extract r ∨ u ∈ G.extract r
    by_contra! no
    have back : (u,v) ∈ G.A := G.symmetric _ e
    exact (lt_irrefl _) ((((ordered_lane e no.1).trans (ordered_cross e no.1)).trans
      (ordered_lane back no.2)).trans (ordered_cross back no.2))

theorem encoding_injective (G : Instance) (C : Finset ℕ) :
    Set.InjOn (G.encode C) (↑(range G.source.n) : Set ℕ) := by
  intro x hx y hy eq
  have m : x < 6*G.n := mem_range.mp hx
  have l : y < 6*G.n := mem_range.mp hy
  unfold encode tier at eq
  split_ifs at eq <;> omega

theorem encode_chain (G : Instance) (C : Finset ℕ) (hj : j < 5) :
    ¬ G.encode C (6*v+j) < G.encode C (6*v+j+1) → v ∈ C ∧ j = 2 := by
  unfold encode tier
  rw [show (6*v+j)/6=v by omega,show (6*v+j+1)/6=v by omega]
  split_ifs <;> first | omega | exact fun _ => ⟨by assumption,by omega⟩

theorem encode_cross (cover : G.Covers C) (edge : (v,u) ∈ G.A) :
    G.encode C (6*v+(5-G.port v u)) < G.encode C (6*u+G.port u v) := by
  obtain ⟨hv,hu,_⟩ := G.bounded _ edge
  change v < G.n at hv
  change u < G.n at hu
  obtain ⟨vu,uv⟩ := ports edge
  have cov : v ∈ C ∨ u ∈ C := cover.2 _ edge
  unfold encode tier
  rw [show (6*v+(5-G.port v u))/6=v by omega,show (6*u+G.port u v)/6=u by omega]
  split_ifs <;> first | omega | tauto

theorem encode_cost (cover : G.Covers C) :
    (losses G.source (G.encode C)).card ≤ C.card := by
  let critical := fun v => (6*v+2,6*v+3)
  have sub : losses G.source (G.encode C) ⊆ C.image critical := by
    intro a ha
    obtain ⟨incl,fail⟩ := mem_filter.mp ha
    rw [source,toList_toFinset] at incl
    rcases mem_union.mp incl with l|c
    · obtain ⟨⟨v,j⟩,h,rfl⟩ := mem_image.mp l
      have hj : j < 5 := mem_range.mp (mem_product.mp h).2
      obtain ⟨hit,rfl⟩ := encode_chain G C hj fail
      exact mem_image.mpr ⟨v,hit,rfl⟩
    · obtain ⟨⟨v,u⟩,e,rfl⟩ := mem_image.mp c
      exact False.elim (fail (encode_cross cover e))
  exact (card_le_card sub).trans card_image_le

theorem exact_source (G : Instance) : sourceOpt G.source + G.cost = G.source.A.length := by
  obtain ⟨r,_,best⟩ := optimal_order G.source
  obtain ⟨cov,bound⟩ := decode G r
  obtain ⟨C,cover,cheap⟩ := G.best
  have a := split_sum G.source G.source_valid r
  have b := split_sum G.source G.source_valid (G.encode C)
  have := cost_le cov
  have := forward_le_opt _ _ (encoding_injective G C)
  have := encode_cost cover
  omega

theorem decode_loss (G : Instance) (r : ℕ → ℕ) :
    (G.extract r).card - G.cost ≤ sourceOpt G.source - forward G.source r := by
  have := G.exact_source
  have := split_sum G.source G.source_valid r
  have := (G.decode r).2
  omega

end Instance

end AllLevelsAPX
