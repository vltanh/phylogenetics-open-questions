module

public import TemporalAugmentation.Projection

@[expose] public section

namespace TemporalAugmentation

open Finset Relation

theorem site_positive {n b : ℕ} {H : Finset (Arc n)} {S : Finset (Port n)}
    (hH : feasible H) (hS : S.Nonempty) (hsite : explainAtMost H S b) : 1 ≤ b := by
  by_contra h
  have hb : b = 0 := by omega
  subst b
  obtain ⟨F, color, hF, hext, hcost⟩ := hsite
  obtain ⟨rank, hrank⟩ := hH.2.2
  have hsame (v : Vertex n) : color v = color Vertex.root := by
    induction hv : rank v using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      by_cases hroot : v = Vertex.root
      · rw [hroot]
      · obtain ⟨u, hu, _⟩ := hF.2.2 v hroot
        have huRank : rank u < k := by simpa [hv] using hrank (u, v) (hF.1 hu)
        suffices color u = color v from this.symm.trans (ih (rank u) huRank u rfl)
        by_contra hh
        have hh' : (F.filter (fun e => color e.1 ≠ color e.2)).Nonempty :=
          ⟨(u, v), mem_filter.mpr ⟨hu, hh⟩⟩
        exact (not_lt_of_ge hcost) (card_pos.mpr hh')
  obtain ⟨u, hu⟩ := hS
  let i : Fin (repetitionCount n) := ⟨0, by simp [repetitionCount]⟩
  have hg : color (Vertex.guard i) = false := hext _ rfl
  have hp : color (Vertex.privateTaxon u i) = true := by
    simpa [topicColor, hu] using hext (.privateTaxon u i) rfl
  exact Bool.false_ne_true (hg.symm.trans ((hsame _).trans ((hsame _).symm.trans hp)))

private theorem topic_cost_one {n : ℕ} {E : GraphEdges n} {H : Finset (Arc n)}
    (hH : feasible H) (hscore : explainsAlignment E H (2 * E.card)) :
    ∀ e ∈ E, ∀ b, explainAtMost H (topic e b) 1 := by
  obtain ⟨costs, hcosts, hsum⟩ := hscore
  have hp (e : Fin n × Fin n) (he : e ∈ E) (b : Bool) : 1 ≤ costs e b :=
    site_positive hH ⟨e.1.castSucc, by cases b <;> simp [topic]⟩ (hcosts e he b)
  intro e he b
  obtain ⟨F, color, hF, hext, hcost⟩ := hcosts e he b
  refine ⟨F, color, hF, hext, hcost.trans ?_⟩
  by_contra hb
  have hstrict : (∑ f ∈ E, (2 : ℕ)) < ∑ f ∈ E, (costs f false + costs f true) :=
    sum_lt_sum (fun f hf => by have hf' := hp f hf false; have hf'' := hp f hf true; omega)
      ⟨e, he, by
        have h₀ := hp e he false
        have h₁ := hp e he true
        cases b <;> omega⟩
  simp only [sum_const, nsmul_eq_mul] at hstrict
  change E.card * 2 < _ at hstrict
  exact (not_lt_of_ge hsum) (by simpa [Nat.mul_comm] using hstrict)

private theorem cast_lt_hub {n : ℕ} (u : Fin n) : u.castSucc < hub n := u.isLt

private theorem topics_force_links {n : ℕ} {H : Finset (Arc n)} {e : Fin n × Fin n}
    (he : e.1 < e.2) (hp : ∀ b, connectedTopic H (topic e b)) :
    link H e.1.castSucc e.2.castSucc ∧
      (link H e.1.castSucc (hub n) ∨ link H e.2.castSucc (hub n)) := by
  have hne : e.1.castSucc ≠ e.2.castSucc := Fin.castSucc_injective n |>.ne he.ne
  have hzu := (cast_lt_hub e.1).ne.symm
  have hzv := (cast_lt_hub e.2).ne.symm
  constructor
  · have hh := hp false e.1.castSucc (by simp [topic]) e.2.castSucc (by simp [topic])
    obtain ⟨q, ⟨_, hq, hl⟩, _⟩ := hh.cases_head.resolve_left hne
    simp [topic] at hq
    rcases hq with hq | hq
    · exact (hl.1 hq.symm).elim
    · exact hq ▸ hl
  · have hh := hp true (hub n) (by simp [topic]) e.1.castSucc (by simp [topic])
    obtain ⟨q, ⟨_, hq, hl⟩, _⟩ := hh.cases_head.resolve_left hzu
    have hflip : link H q (hub n) := by
      obtain ⟨hne', arc, harc, ha⟩ := hl
      exact ⟨hne'.symm, arc, harc, ha.symm⟩
    simp [topic] at hq
    rcases hq with hq | hq | hq
    · exact Or.inl (hq ▸ hflip)
    · exact Or.inr (hq ▸ hflip)
    · exact (hl.1 hq.symm).elim

private def projectedArc {n : ℕ} (e : Arc n) : Option (Port n × Port n) := do
  let u ← owner e.1
  let v ← owner e.2
  pure (min u v, max u v)

private theorem some_mem_projected {n : ℕ} {H : Finset (Arc n)} {u v : Port n}
    (huv : u ≤ v) (h : link H u v) : some (u, v) ∈ H.image projectedArc := by
  obtain ⟨_, e, he, hdir⟩ := h
  refine mem_image.mpr ⟨e, he, ?_⟩
  rcases hdir with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · simp [projectedArc, hu, hv, min_eq_left huv, max_eq_right huv]
  · simp [projectedArc, hu, hv, min_eq_right huv, max_eq_left huv]

theorem cover_from_augmentation {n : ℕ} (E : GraphEdges n) (H : Finset (Arc n))
    (hE : simpleGraph E) (hH : feasible H) (hsize : H.card ≤ transferLimit n)
    (hscore : explainsAlignment E H (2 * E.card)) :
    cover E (projectedCover H) ∧ E.card + (projectedCover H).card ≤ H.card := by
  classical
  have hl (e : Fin n × Fin n) (he : e ∈ E) :=
    topics_force_links (hE e he) (fun b => score_one_projection H (topic e b)
      hH hsize (topic_cost_one hH hscore e he b))
  have hC (u : Fin n) : u ∈ projectedCover H ↔ link H u.castSucc (hub n) := by
    simp [projectedCover]
  constructor
  · intro e he
    exact (hl e he).2.imp (hC e.1).mpr (hC e.2).mpr
  · let fromE : (Fin n × Fin n) ↪ Option (Port n × Port n) :=
      ⟨fun e => some (e.1.castSucc, e.2.castSucc), by
        intro a b he
        have hp := Option.some.inj he
        exact Prod.ext (Fin.castSucc_injective n (congrArg Prod.fst hp))
          (Fin.castSucc_injective n (congrArg Prod.snd hp))⟩
    let fromC : Fin n ↪ Option (Port n × Port n) :=
      ⟨fun a => some (a.castSucc, hub n), by
        intro a b he
        exact Fin.castSucc_injective n (congrArg Prod.fst (Option.some.inj he))⟩
    let X := E.map fromE
    let Y := (projectedCover H).map fromC
    have hd : Disjoint X Y := by
      apply disjoint_left.mpr
      intro e he hf
      obtain ⟨a, _, ha⟩ := mem_map.mp he
      obtain ⟨b, _, hb⟩ := mem_map.mp hf
      have hh : a.2.castSucc = hub n := congrArg Prod.snd (Option.some.inj (ha.trans hb.symm))
      exact (cast_lt_hub a.2).ne hh
    have hs : X ∪ Y ⊆ H.image projectedArc := by
      intro e he
      rcases mem_union.mp he with h | h
      · obtain ⟨a, ha, rfl⟩ := mem_map.mp h
        exact some_mem_projected (show a.1.castSucc ≤ a.2.castSucc from (hE a ha).le) (hl a ha).1
      · obtain ⟨b, hb, rfl⟩ := mem_map.mp h
        exact some_mem_projected (cast_lt_hub b).le ((hC b).mp hb)
    calc
      E.card + (projectedCover H).card = (X ∪ Y).card := by
        simp [card_union_of_disjoint hd, X, Y]
      _ ≤ (H.image projectedArc).card := card_le_card hs
      _ ≤ H.card := card_image_le

end TemporalAugmentation
