module

public import HaplotypeCuts.GraphDefs
public import HaplotypeCuts.Parity
public import HaplotypeCuts.Main

@[expose] public section

namespace HaplotypeCuts

open Finset

variable {J : Type*} {V : Vertices J} {E : Edges J} {v u : Haplotype J} {S : Finset (Genotype J)}

theorem graph_density (graph : Narrow V E) (ne : V.Nonempty) :
    2 * E.card ≤ 3 * (V.card - 1) := by
  classical
  obtain ⟨w, hw⟩ := ne
  let : Nonempty V := ⟨⟨w, hw⟩⟩
  have ends : ∀ e : E, ∃ x y : V, x ≠ y ∧ e.val = {x.val, y.val} := by
    intro e
    obtain ⟨sub, size⟩ := graph.edge e.val e.property
    obtain ⟨x, y, hn, he⟩ := card_eq_two.mp size
    rw [he] at sub
    exact ⟨⟨x, sub (by simp)⟩, ⟨y, sub (by simp)⟩, fun h => hn (congrArg Subtype.val h), he⟩
  choose a b hn pair using ends
  have simple : ∀ e f, (a e = a f ∧ b e = b f) ∨ (a e = b f ∧ b e = a f) → e = f := by
    intro e f h
    apply Subtype.ext
    rw [pair e, pair f]
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, h']
    rw [h, h', pair_comm]
  have sep : ∀ x y : V, x ≠ y → ∃ c : Cut V, cutSize a b c ≤ 2 ∧ c x ≠ c y := by
    intro x y h
    obtain ⟨i, hi⟩ : ∃ i, x.val i ≠ y.val i := by
      by_contra! hn
      exact h (Subtype.ext (funext hn))
    refine ⟨coordinateCut Subtype.val i, ?_, (coordinateCut_ne_iff _ _ _ _).mpr hi⟩
    apply le_trans _ (graph.capacity i)
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro e he
    have hcut := (coordinateCut_ne_iff _ _ _ _).mp (mem_filter.mp he).2
    exact mem_filter.mpr ⟨e.property, (a e).val, by rw [pair e]; simp, (b e).val,
      by rw [pair e]; simp, hcut⟩
  obtain ⟨cert⟩ := cutCertificate_exists a b 2 sep
  simpa using certificate_density a b cert hn simple

variable [Fintype J]

/-- `lem:width` A nonempty graph with small coordinate cuts has a low-degree vertex. -/
theorem fringe_nonempty (graph : Narrow V E) (ne : V.Nonempty) :
    (fringe V E).Nonempty := by
  have sum : ∑ v ∈ V, (incident E v).card = E.card * 2 := by
    simp only [incident, card_filter]
    rw [sum_comm]
    apply sum_const_nat
    intro e he
    obtain ⟨sub, size⟩ := graph.edge e he
    rw [sum_ite_mem, inter_eq_right.mpr sub]
    simp [size]
  by_contra hn
  have contra : ∑ _ ∈ V, 3 ≤ ∑ v ∈ V, (incident E v).card := by
    apply sum_le_sum
    intro v hv
    exact Nat.lt_of_not_ge (fun h => hn ⟨v, mem_filter.mpr ⟨hv, h⟩⟩)
  rw [sum, sum_const] at contra
  have pos := card_pos.mpr ne
  have bound := graph_density graph ne
  simp only [smul_eq_mul] at contra
  omega

theorem neighbor_count (graph : Narrow V E) (v : Haplotype J) :
    (neighbors E v).card ≤ (incident E v).card := by
  apply card_biUnion_le.trans
  have h : ∀ e ∈ incident E v, (e.erase v).card = 1 := by
    intro e he
    obtain ⟨he, hv⟩ := mem_filter.mp he
    have size := (graph.edge e he).2
    have r := card_erase_add_one hv
    omega
  rw [sum_const_nat h, Nat.mul_one]

theorem neighbors_subset (graph : Narrow V E) (v : Haplotype J) :
    neighbors E v ⊆ V.erase v := by
  intro x hx
  obtain ⟨e, he, hx⟩ := mem_biUnion.mp hx
  exact mem_erase.mpr ⟨(mem_erase.mp hx).1,
    (graph.edge e (mem_filter.mp he).1).1 (mem_erase.mp hx).2⟩

theorem fill_away (E : Edges J) (v : Haplotype J) : away E v ⊆ fill E v := by
  unfold fill
  dsimp only
  split <;> simp

theorem fill_count (E : Edges J) (v : Haplotype J) (i : J) :
    ((fill E v).filter (Cross i)).card ≤ (E.filter (Cross i)).card := by
  let N := neighbors E v
  have sub : (away E v).filter (Cross i) ⊆ E.filter (Cross i) :=
    filter_subset_filter _ (filter_subset ..)
  by_cases two : N.card = 2
  · rw [show fill E v = insert N (away E v) by simp [fill, N, show (neighbors E v).card = 2 from two]]
    by_cases cross : Cross i N
    · obtain ⟨x, hx, y, hy, ne⟩ := cross
      have differ : ∃ z ∈ N, z i ≠ v i := by
        by_cases h : x i = v i
        · exact ⟨y, hy, fun hy => ne (h.trans hy.symm)⟩
        exact ⟨x, hx, h⟩
      obtain ⟨z, hz, hn⟩ := differ
      obtain ⟨e, he, hz⟩ := mem_biUnion.mp hz
      obtain ⟨he, hv⟩ := mem_filter.mp he
      have em : e ∈ E.filter (Cross i) := mem_filter.mpr ⟨he, z, (mem_erase.mp hz).2, v, hv, hn⟩
      have drop : (away E v).filter (Cross i) ⊆ (E.filter (Cross i)).erase e := by
        intro t th
        exact mem_erase.mpr ⟨fun eq => (mem_filter.mp (mem_filter.mp th).1).2 (eq ▸ hv), sub th⟩
      rw [filter_insert, ite_eq_left (show Cross i N from ⟨x, hx, y, hy, ne⟩)]
      exact (card_insert_le ..).trans ((Nat.add_le_add_right (card_le_card drop) _).trans
        (card_erase_add_one em).le)
    rw [filter_insert, ite_eq_right cross]
    exact card_le_card sub
  rw [show fill E v = away E v by simp [fill, show (neighbors E v).card ≠ 2 from two]]
  exact card_le_card sub

theorem fill_narrow (graph : Narrow V E) (v : Haplotype J) :
    Narrow (V.erase v) (fill E v) := by
  refine ⟨?_, fun i => (fill_count E v i).trans (graph.capacity i)⟩
  intro e he
  have aux (h : e ∈ away E v) : e ⊆ V.erase v ∧ e.card = 2 := by
    obtain ⟨he, hv⟩ := mem_filter.mp h
    obtain ⟨sub, size⟩ := graph.edge e he
    exact ⟨fun x hx => mem_erase.mpr ⟨fun eq => hv (eq ▸ hx), sub hx⟩, size⟩
  unfold fill at he
  dsimp only at he
  split at he
  · rcases mem_insert.mp he with rfl | he
    · exact ⟨neighbors_subset graph _, by assumption⟩
    exact aux he
  exact aux he

/-- `lem:width` Elimination keeps the capacity bound and leaves at most two neighbors. -/
theorem small_step (graph : Narrow V E) (hv : v ∈ fringe V E) :
    (neighbors E v).card ≤ 2 ∧ Narrow (V.erase v) (fill E v) :=
  ⟨(neighbor_count graph v).trans (mem_filter.mp hv).2, fill_narrow graph _⟩

variable [LinearOrder J]

theorem phaseEdge_eq (S : Finset (Genotype J)) (g : Genotype J) :
    phaseEdge S g = {reference S g, otherHaplotype g (reference S g)} := rfl

theorem phaseEdge_subset {g : Genotype J} (hg : g ∈ S) : phaseEdge S g ⊆ support S := by
  rw [support_eq, phaseEdge_eq]
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact mem_union_left _ (mem_image_of_mem _ hg)
  rw [mem_singleton.mp hx]
  exact mem_union_right _ (mem_image_of_mem (fun f => otherHaplotype f (reference S f)) hg)

/-- `lem:width` Every coordinate cuts at most two canonical edges. -/
theorem phaseGraph_narrow (sp : Sparse S 2) : Narrow (support S) (phaseGraph S) := by
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨h, size⟩ := mem_filter.mp he
    obtain ⟨g, hg, rfl⟩ := mem_image.mp h
    exact ⟨phaseEdge_subset hg, size⟩
  intro i
  apply le_trans _ (sp i)
  apply card_le_card_of_surjOn (phaseEdge S)
  intro e he
  obtain ⟨he, x, hx, y, hy, ne⟩ := mem_filter.mp he
  obtain ⟨g, hg, rfl⟩ := mem_image.mp (mem_filter.mp he).1
  refine ⟨g, mem_filter.mpr ⟨hg, ?_⟩, rfl⟩
  rw [← reference_resolves S g, blend_two_iff]
  simp only [phaseEdge_eq, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first
    | exact ne
    | exact ne.symm
    | exact (ne rfl).elim

end HaplotypeCuts
