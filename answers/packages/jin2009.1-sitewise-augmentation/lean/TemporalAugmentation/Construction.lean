module

public import TemporalAugmentation.Defs

@[expose] public section

namespace TemporalAugmentation

open Finset

private def chosenParent {n : ℕ} (incoming : Port n → Option (Port n)) :
    Vertex n → Option (Vertex n)
  | .port u => some ((incoming u).elim Vertex.root Vertex.port)
  | v => parent v

private theorem one_change_from_incoming {n : ℕ} {H : Finset (Arc n)}
    {S : Finset (Port n)} (entry : Port n) (incoming : Port n → Option (Port n))
    (hzero : ∀ u, u ∉ S ∨ u = entry → incoming u = none)
    (hinside : ∀ u ∈ S, u ≠ entry →
      ∃ v ∈ S, incoming u = some v ∧ (Vertex.port v, Vertex.port u) ∈ H) :
    explainAtMost H S 1 := by
  let F : Finset (Arc n) := univ.filter (fun e => chosenParent incoming e.2 = some e.1)
  let color := topicColor S
  have hf (u v : Vertex n) : (u, v) ∈ F ↔ chosenParent incoming v = some u := by simp [F]
  have hv (u v : Vertex n) (h : parent v = some u) : (u, v) ∈ (vertical : Finset (Arc n)) :=
    mem_filter.mpr ⟨mem_univ _, h⟩
  have hen (u : Port n) : ∃ v : Vertex n, chosenParent incoming (.port u) = some v := ⟨_, rfl⟩
  refine ⟨F, color, ⟨?_, ?_, ?_⟩, fun v _ => rfl, ?_⟩
  · rintro ⟨a, b⟩ hh
    have hp := (hf a b).mp hh
    cases b with
    | root => simp [chosenParent, parent] at hp
    | guard i => exact mem_union_left H (hv _ _ hp)
    | privateTaxon u i => exact mem_union_left H (hv _ _ hp)
    | port u =>
      by_cases hz : u ∉ S ∨ u = entry
      · apply mem_union_left H
        exact hv _ _ (by simpa [chosenParent, hzero u hz, parent] using hp)
      · push Not at hz
        obtain ⟨v, _, hsome, hH⟩ := hinside u hz.1 hz.2
        apply mem_union_right vertical
        have he : Vertex.port v = a := by simpa [chosenParent, hsome] using hp
        exact he ▸ hH
  · intro u hh
    have := (hf u .root).mp hh
    simp [chosenParent, parent] at this
  · intro v hvr
    have hm : ∃ a, chosenParent incoming v = some a := by
      cases v with
      | root => exact (hvr rfl).elim
      | port u => exact hen u
      | guard i => exact ⟨.root, rfl⟩
      | privateTaxon u i => exact ⟨.port u, rfl⟩
    obtain ⟨a, ha⟩ := hm
    exact ⟨a, (hf a v).mpr ha, fun b hb => Option.some.inj (((hf b v).mp hb).symm.trans ha)⟩
  · apply le_trans (card_le_card (s := F.filter (fun e => color e.1 ≠ color e.2))
      (t := {(Vertex.root, Vertex.port entry)}) ?_) (by simp)
    rintro ⟨a, b⟩ hh
    have hp := (hf a b).mp (mem_filter.mp hh).1
    have hdiff := (mem_filter.mp hh).2
    cases b with
    | root => simp [chosenParent, parent] at hp
    | guard i =>
      have ha : Vertex.root = a := by simpa [chosenParent, parent] using hp
      exact (hdiff (by simp [← ha, color, topicColor])).elim
    | privateTaxon u i =>
      have ha : Vertex.port u = a := by simpa [chosenParent, parent] using hp
      exact (hdiff (by simp [← ha, color, topicColor])).elim
    | port u =>
      by_cases hu : u = entry
      · subst u
        have ha : Vertex.root = a := by simpa [chosenParent, hzero entry (Or.inr rfl)] using hp
        simp [← ha]
      · by_cases hs : u ∈ S
        · obtain ⟨v, hv, hsome, _⟩ := hinside u hs hu
          have ha : Vertex.port v = a := by simpa [chosenParent, hsome] using hp
          exact (hdiff (by simp [← ha, color, topicColor, hs, hv])).elim
        · have ha : Vertex.root = a := by simpa [chosenParent, hzero u (Or.inl hs)] using hp
          exact (hdiff (by simp [← ha, color, topicColor, hs])).elim

private def orderCover {n : ℕ} (C : Finset (Fin n)) (u : Fin n) : ℕ :=
  if u ∈ C then u.val + 1 else n + u.val + 1

private theorem orderCover_injective {n : ℕ} (C : Finset (Fin n)) :
    Function.Injective (orderCover C) := by
  intro u v h
  have hu := u.isLt
  have hv := v.isLt
  unfold orderCover at h
  apply Fin.ext
  split_ifs at h <;> omega

private def portOrder {n : ℕ} (C : Finset (Fin n)) : Port n → ℕ :=
  Fin.lastCases 0 (orderCover C)

private theorem portOrder_bound {n : ℕ} (C : Finset (Fin n)) (u : Port n) :
    portOrder C u ≤ 2 * n := by
  induction u using Fin.lastCases with
  | last => simp [portOrder]
  | cast u =>
    have hu := u.isLt
    simp only [portOrder, Fin.lastCases_castSucc, orderCover]
    split_ifs <;> omega

private def temporalLayer {n : ℕ} : Vertex n → ℕ
  | .root => 0
  | .port _ => 1
  | .guard _ | .privateTaxon _ _ => 2

private def rankOf {n : ℕ} (C : Finset (Fin n)) : Vertex n → ℕ
  | .root => 0
  | .port u => 1 + portOrder C u
  | .guard _ | .privateTaxon _ _ => 2 * n + 2

private theorem port_order_feasible {n : ℕ} (C : Finset (Fin n)) (H : Finset (Arc n))
    (hport : ∀ e ∈ H, ∃ a b, e = (Vertex.port a, Vertex.port b) ∧ portOrder C a < portOrder C b) :
    feasible H := by
  have hw {e : Arc n} (he : e ∈ vertical) : parent e.2 = some e.1 := (mem_filter.mp he).2
  refine ⟨?_, ⟨temporalLayer, ?_, ?_⟩, ⟨rankOf C, ?_⟩⟩
  · intro e he
    obtain ⟨a, b, rfl, _⟩ := hport e he
    exact ⟨by intro he'; have hp := hw he'; simp [parent] at hp, rfl⟩
  · rintro ⟨a, b⟩ he
    have h := hw he
    cases b <;> simp [parent] at h <;> subst a <;> simp [temporalLayer]
  · intro e he
    obtain ⟨a, b, rfl, _⟩ := hport e he
    rfl
  · rintro ⟨a, b⟩ he
    rcases mem_union.mp he with hv | hh
    · have hp := hw hv
      cases b with
      | root => simp [parent] at hp
      | port u => simp [parent] at hp; subst a; simp [rankOf]
      | guard i => simp [parent] at hp; subst a; simp [rankOf]
      | privateTaxon u i =>
        simp [parent] at hp
        subst a
        have hh := portOrder_bound C u
        simp [rankOf]
        omega
    · obtain ⟨u, v, h, hlt⟩ := hport _ hh
      cases h
      exact Nat.add_lt_add_left hlt _


private def orderedEdge {n : ℕ} (C : Finset (Fin n)) (e : Fin n × Fin n) : Fin n × Fin n :=
  if orderCover C e.1 < orderCover C e.2 then e else e.swap

private theorem orderedEdge_injOn {n : ℕ} (E : GraphEdges n) (C : Finset (Fin n))
    (hE : simpleGraph E) : Set.InjOn (orderedEdge C) ↑E := by
  intro a ha b hb h
  have aa := hE a ha
  have bb := hE b hb
  unfold orderedEdge at h
  split_ifs at h
  · exact h
  · have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [Prod.fst_swap, Prod.snd_swap] at h₁ h₂
    exact (lt_asymm aa (by simpa [← h₁, ← h₂] using bb)).elim
  · have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [Prod.fst_swap, Prod.snd_swap] at h₁ h₂
    exact (lt_asymm aa (by simpa [h₁, h₂] using bb)).elim
  · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

private def encodeArc {n : ℕ} (e : Fin n × Fin n) : Arc n :=
  (Vertex.port e.1.castSucc, Vertex.port e.2.castSucc)

private theorem encodeArc_injective {n : ℕ} : Function.Injective (@encodeArc n) := by
  intro a b h
  apply Prod.ext
  · exact Fin.castSucc_injective n (Vertex.port.inj (congrArg Prod.fst h))
  · exact Fin.castSucc_injective n (Vertex.port.inj (congrArg Prod.snd h))

private theorem oriented_earlier_in_cover {n : ℕ} {C : Finset (Fin n)} {a b : Fin n}
    (h : orderCover C a < orderCover C b) (hc : a ∈ C ∨ b ∈ C) : a ∈ C := by
  rcases hc with ha | hb
  · exact ha
  · by_contra ha
    have hlt := b.isLt
    simp only [orderCover, ite_eq_right ha, ite_eq_left hb] at h
    omega

private theorem two_port_site {n : ℕ} {H : Finset (Arc n)} {a b : Port n}
    (hab : a ≠ b) (hH : (Vertex.port a, Vertex.port b) ∈ H) :
    explainAtMost H {a, b} 1 := by
  refine one_change_from_incoming a (fun u => if u = b then some a else none) ?_ ?_
  · intro u h
    have hu : u ≠ b := by
      rintro rfl
      simp [hab.symm] at h
    simp [hu]
  · intro u hu hne
    have he : u = b := (mem_insert.mp hu).resolve_left hne |> mem_singleton.mp
    exact ⟨a, by simp, by simp [he], he ▸ hH⟩

private theorem three_port_site {n : ℕ} {H : Finset (Arc n)} {a b z : Port n}
    (haz : a ≠ z) (hbz : b ≠ z) (hab : a ≠ b)
    (habH : (Vertex.port a, Vertex.port b) ∈ H) (hzaH : (Vertex.port z, Vertex.port a) ∈ H) :
    explainAtMost H {a, b, z} 1 := by
  refine one_change_from_incoming z
    (fun u => if u = b then some a else if u = a then some z else none) ?_ ?_
  · intro u h
    have hu : u ≠ b := by
      rintro rfl
      simp [hbz] at h
    have hv : u ≠ a := by
      rintro rfl
      simp [haz] at h
    simp [hu, hv]
  · intro u hu hne
    have he : u = a ∨ u = b := by simpa [hne] using hu
    rcases he with rfl | rfl
    · exact ⟨z, by simp, by simp [hab], hzaH⟩
    · exact ⟨a, by simp, by simp, habH⟩

theorem augmentation_from_cover {n : ℕ} (E : GraphEdges n) (C : Finset (Fin n))
    (hE : simpleGraph E) (hC : cover E C) :
    ∃ H : Finset (Arc n), feasible H ∧
      (∀ e ∈ H, ∃ u v : Port n, e = (Vertex.port u, Vertex.port v)) ∧
      explainsAlignment E H (2 * E.card) ∧ H.card = E.card + C.card := by
  classical
  let fromE := fun e => encodeArc (orderedEdge C e)
  let fromC := fun u : Fin n => (Vertex.port (hub n), Vertex.port u.castSucc)
  let arcsE := E.image fromE
  let arcsC := C.image fromC
  let H := arcsE ∪ arcsC
  have order_lt (e : Fin n × Fin n) (he : e ∈ E) :
      orderCover C (orderedEdge C e).1 < orderCover C (orderedEdge C e).2 := by
    unfold orderedEdge
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (le_of_not_gt h)
        (fun hn => (hE e he).ne ((orderCover_injective C hn).symm))
  have portEdge (e : Arc n) (he : e ∈ H) :
      ∃ a b, e = (Vertex.port a, Vertex.port b) ∧ portOrder C a < portOrder C b := by
    rcases mem_union.mp he with he | he
    · obtain ⟨f, hf, rfl⟩ := mem_image.mp he
      exact ⟨_, _, rfl, by simpa [portOrder] using order_lt f hf⟩
    · obtain ⟨u, _, rfl⟩ := mem_image.mp he
      exact ⟨_, _, rfl, by simp [hub, portOrder, orderCover]; split_ifs; omega⟩
  refine ⟨H, port_order_feasible C H portEdge,
    fun e he => (portEdge e he).imp (fun u h => h.imp fun v hv => hv.1), ?_, ?_⟩
  · refine ⟨fun _ _ => 1, ?_, by simp [Nat.mul_comm]⟩
    intro e he b
    let f := orderedEdge C e
    have hl : orderCover C f.1 < orderCover C f.2 := order_lt e he
    have hcover : f.1 ∈ C ∨ f.2 ∈ C := by
      have hc := hC e he
      dsimp [f, orderedEdge]
      split_ifs <;> simpa [or_comm] using hc
    have hf : f.1.castSucc ≠ f.2.castSucc :=
      Fin.castSucc_injective n |>.ne (fun h => hl.ne (congrArg (orderCover C) h))
    have h1 : (Vertex.port f.1.castSucc, Vertex.port f.2.castSucc) ∈ H :=
      mem_union_left _ (mem_image.mpr ⟨e, he, rfl⟩)
    have h2 : (Vertex.port (hub n), Vertex.port f.1.castSucc) ∈ H :=
      mem_union_right _ (mem_image.mpr ⟨f.1, oriented_earlier_in_cover hl hcover, rfl⟩)
    have hf1 : f.1.castSucc ≠ hub n := (show f.1.castSucc < hub n from f.1.isLt).ne
    have hf2 : f.2.castSucc ≠ hub n := (show f.2.castSucc < hub n from f.2.isLt).ne
    have htopic : topic e b = topic f b := by
      dsimp [f, orderedEdge]
      split_ifs
      · rfl
      · cases b <;> ext u <;> simp [topic, or_comm, or_left_comm]
    rw [htopic]
    cases b
    · exact two_port_site hf h1
    · exact three_port_site hf1 hf2 hf h1 h2
  · have hdis : Disjoint arcsE arcsC := by
      apply disjoint_left.mpr
      intro e he hc
      obtain ⟨a, _, ha⟩ := mem_image.mp he
      obtain ⟨b, _, hb⟩ := mem_image.mp hc
      have hh := Vertex.port.inj (congrArg Prod.fst (ha.trans hb.symm))
      exact (show (orderedEdge C a).1.castSucc < hub n from (orderedEdge C a).1.isLt).ne hh
    have hcountE : arcsE.card = E.card :=
      card_image_of_injOn (fun a ha b hb he => orderedEdge_injOn E C hE ha hb (encodeArc_injective he))
    have hcountC : arcsC.card = C.card := card_image_of_injective _ (by
      intro u v h
      exact Fin.castSucc_injective n (Vertex.port.inj (congrArg Prod.snd h)))
    rw [card_union_of_disjoint hdis, hcountE, hcountC]

end TemporalAugmentation
