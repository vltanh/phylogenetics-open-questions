module

public import SubnetworkDistance.Defs

@[expose] public section

namespace SubnetworkDistance

open scoped Classical

private theorem cone_node (G : Graph) (r x : ℕ) :
    x ∈ (cone G r).nodes ↔ x ∈ G.nodes ∧ reachable G r x := by
  simp [cone]

private theorem cone_arc (G : Graph) (r x y : ℕ) :
    arc (cone G r) x y ↔ reachable G r x ∧ reachable G r y ∧ arc G x y := by
  constructor
  · exact fun h => of_decide_eq_true h
  · exact fun h => decide_eq_true h

private theorem cone_children (G : Graph) (r x : ℕ) (hx : x ∈ (cone G r).nodes) :
    children (cone G r) x = children G x := by
  have hr := ((cone_node G r x).mp hx).2
  ext y
  simp only [children, Finset.mem_filter, cone_node, cone_arc]
  constructor
  · exact fun h => ⟨h.1.1, h.2.2.2⟩
  · intro h
    have hy : reachable G r y := hr.tail h.2
    exact ⟨⟨h.1, hy⟩, hr, hy, h.2⟩

theorem cone_closed (G : Graph) (t u : ℕ) (h : Valid G) (hc : ChildCondition G t)
    (hu : u ∈ G.nodes) :
    Valid (cone G u) ∧ Rooted (cone G u) ∧ ChildCondition (cone G u) t := by
  have hu' := (cone_node G u u).mpr ⟨hu, Relation.ReflTransGen.refl⟩
  obtain ⟨rank, hrank⟩ := h.2.1
  refine ⟨⟨?_, ⟨rank, ?_⟩, ?_, ?_⟩, ⟨u, hu', ?_⟩, ?_⟩
  · intro a b hab
    obtain ⟨ha, hb, he⟩ := (cone_arc G u a b).mp hab
    exact ⟨(cone_node G u a).mpr ⟨(h.1 a b he).1, ha⟩,
      (cone_node G u b).mpr ⟨(h.1 a b he).2, hb⟩⟩
  · exact fun a b hab => hrank a b ((cone_arc G u a b).mp hab).2.2
  · intro v hv
    rw [cone_children G u v hv]
    exact h.2.2.1 v ((cone_node G u v).mp hv).1
  · intro a ha b hb x hax hbx
    exact h.2.2.2 a ((cone_node G u a).mp ha).1 b ((cone_node G u b).mp hb).1 x hax hbx
  · intro v hv
    have hr := ((cone_node G u v).mp hv).2
    clear hv
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b hu he ih => exact ih.tail ((cone_arc G u a b).mpr ⟨hu, hu.tail he, he⟩)
  · intro a ha hn
    rw [cone_children G u a ha] at hn
    obtain ⟨b, hb, hbound⟩ := hc a ((cone_node G u a).mp ha).1 hn
    refine ⟨b, by rwa [cone_children G u a ha], ?_⟩
    apply le_trans (Finset.card_le_card ?_) hbound
    intro w hw
    obtain ⟨hw, hwb⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr
      ⟨((cone_node G u w).mp hw).1, ((cone_arc G u w b).mp hwb).2.2⟩

theorem bounded_indegree_child (G : Graph) (d : ℕ)
    (h : ∀ v ∈ G.nodes, 1 < (parents G v).card → (parents G v).card ≤ d) :
    ChildCondition G (max 1 d) := by
  intro u _ hu
  obtain ⟨v, hv⟩ := hu
  refine ⟨v, hv, ?_⟩
  have hm : v ∈ G.nodes := (Finset.mem_filter.mp hv).1
  by_cases hl : (parents G v).card ≤ 1
  · exact hl.trans (le_max_left _ _)
  · exact (h v hm (by omega)).trans (le_max_right _ _)

private def singled (G : Graph) (t k u : ℕ) : Prop :=
  ∀ y ∈ G.nodes, partitionAt G t k u y → u = y

private theorem partition_refl (G : Graph) (t k v : ℕ) :
    partitionAt G t k v v := by
  induction k with
  | zero => rfl
  | succ k ih => exact ⟨⟨ih, fun _ _ => ⟨rfl, rfl⟩⟩, Or.inl rfl⟩

private theorem singled_later {G : Graph} {t k l u : ℕ}
    (h : singled G t k u) (hl : k ≤ l) : singled G t l u := by
  induction hl with
  | refl => exact h
  | step _ ih => exact fun y hy hp => ih y hy hp.1.1

private theorem sink_singled {G : Graph} {t x : ℕ} (h : Valid G) (hx : x ∈ G.nodes)
    (sink : children G x = ∅) : singled G t 0 x := by
  have hsome := (h.2.2.1 x hx).mpr sink
  cases hlabel : G.label x with
  | none => simp [hlabel] at hsome
  | some a =>
    intro y hy hp
    exact h.2.2.2 x hx y hy a hlabel (hp.symm.trans hlabel)

private theorem parent_split {G : Graph} {t k u v : ℕ} (hv : v ∈ children G u)
    (hbound : (parents G v).card ≤ t) (hs : singled G t k v) :
    singled G t (k + 1) u := by
  intro y hy hp
  rcases hp.2 with he | hlarge
  · exact he
  · have hsize :
        blockSize G (refine G (partitionAt G t k)) u ≤ (parents G v).card := by
      apply Finset.card_le_card
      intro w hw
      obtain ⟨hw, hr⟩ := Finset.mem_filter.mp hw
      have hv' := (Finset.mem_filter.mp hv).1
      have hc := (hr.2 v hv').1
      have he : ((children G u).filter (partitionAt G t k v)).Nonempty :=
        ⟨v, Finset.mem_filter.mpr ⟨hv, partition_refl G t k v⟩⟩
      have hpos := Finset.card_pos.mpr he
      rw [hc] at hpos
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      obtain ⟨ha, hc⟩ := Finset.mem_filter.mp ha
      have eq := hs a (Finset.mem_filter.mp ha).1 hc
      rw [← eq] at ha
      exact Finset.mem_filter.mpr ⟨hw, (Finset.mem_filter.mp ha).2⟩
    exact False.elim (by omega)

private def rankSize (G : Graph) (rank : ℕ → ℕ) (x : ℕ) : ℕ :=
  (G.nodes.filter (fun y => rank x < rank y)).card

private theorem rankSize_lt {G : Graph} {rank : ℕ → ℕ} {u v : ℕ}
    (hv : v ∈ G.nodes) (h : rank u < rank v) : rankSize G rank v < rankSize G rank u := by
  apply Finset.card_lt_card
  have hsub : G.nodes.filter (fun y => rank v < rank y) ⊆
      G.nodes.filter (fun y => rank u < rank y) := by
    intro w hw
    have hw := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hw.1, h.trans hw.2⟩
  refine hsub.ssubset_of_ne ?_
  intro hsame
  have hv' : v ∈ G.nodes.filter (fun y => rank u < rank y) := Finset.mem_filter.mpr ⟨hv, h⟩
  rw [← hsame] at hv'
  exact (Nat.lt_irrefl _) (Finset.mem_filter.mp hv').2

theorem split_discrete (G : Graph) (t : ℕ) (h : Valid G) (hc : ChildCondition G t)
    (x y : ℕ) (hx : x ∈ G.nodes) (hy : y ∈ G.nodes) :
    partitionAt G t G.nodes.card x y ↔ x = y := by
  obtain ⟨rank, hrank⟩ := h.2.1
  have hstep (m : ℕ) : ∀ u ∈ G.nodes, rankSize G rank u = m → singled G t m u := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro u hu hm
      by_cases he : children G u = ∅
      · exact singled_later (sink_singled h hu he) (Nat.zero_le m)
      · obtain ⟨v, hv, hbound⟩ := hc u hu (Finset.ne_empty_iff_nonempty.mp he)
        have hv' := Finset.mem_filter.mp hv
        have hd := rankSize_lt hv'.1 (hrank u v hv'.2)
        rw [hm] at hd
        have hs := ih (rankSize G rank v) hd v hv'.1 rfl
        exact singled_later (parent_split hv hbound hs) (by omega)
  have hm : rankSize G rank x ≤ G.nodes.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  constructor
  · exact singled_later (hstep _ x hx rfl) hm y hy
  · rintro rfl
    exact partition_refl _ _ _ _

theorem address_unique (G : Graph) (h : Valid G) (u v a n : ℕ)
    (hu : u ∈ G.nodes) (hv : v ∈ G.nodes)
    (p : HasAddress G u a n) (q : HasAddress G v a n) : u = v := by
  induction n generalizing u v with
  | zero => exact h.2.2.2 u hu v hv a p q
  | succ n ih =>
    obtain ⟨w, hw, hcard, hp⟩ := p
    obtain ⟨z, hz, _, hq⟩ := q
    obtain ⟨hwn, hwu⟩ := Finset.mem_filter.mp hw
    obtain ⟨hzn, hzv⟩ := Finset.mem_filter.mp hz
    have eq := ih w z hwn hzn hp hq
    subst z
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard
    have hu' : u ∈ parents G w := Finset.mem_filter.mpr ⟨hu, hwu⟩
    have hv' : v ∈ parents G w := Finset.mem_filter.mpr ⟨hv, hzv⟩
    rw [hb, Finset.mem_singleton] at hu' hv'
    exact hu'.trans hv'.symm

theorem address_exists (G : Graph) (h : Valid G) (hc : ChildCondition G 1)
    (u : ℕ) (hu : u ∈ G.nodes) : ∃ a n, HasAddress G u a n := by
  obtain ⟨rank, hrank⟩ := h.2.1
  have hh (m : ℕ) : ∀ v ∈ G.nodes, rankSize G rank v = m → ∃ a n, HasAddress G v a n := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro v hv hm
      by_cases he : children G v = ∅
      · have hsome := (h.2.2.1 v hv).mpr he
        cases hlabel : G.label v with
        | none => simp [hlabel] at hsome
        | some a => exact ⟨a, 0, hlabel⟩
      · obtain ⟨w, hw, hbound⟩ := hc v hv (Finset.ne_empty_iff_nonempty.mp he)
        have hw' := Finset.mem_filter.mp hw
        have hd := rankSize_lt hw'.1 (hrank v w hw'.2)
        rw [hm] at hd
        obtain ⟨a, n, ha⟩ := ih _ hd w hw'.1 rfl
        have hpos : 0 < (parents G w).card := Finset.card_pos.mpr
          ⟨v, Finset.mem_filter.mpr ⟨hv, hw'.2⟩⟩
        exact ⟨a, n + 1, w, hw, by omega, ha⟩
  exact hh _ u hu rfl

private theorem key_has_address {G : Graph} {u : ℕ} (h : ∃ a n, HasAddress G u a n) :
    HasAddress G u (key G u).1 (key G u).2 := by
  have ht : {a : ℕ | ∃ n, HasAddress G u a n}.Nonempty := by
    obtain ⟨a, n, hp⟩ := h
    exact ⟨a, n, hp⟩
  have hlen : {n : ℕ | HasAddress G u (sInf {a : ℕ | ∃ n, HasAddress G u a n}) n}.Nonempty :=
    Nat.sInf_mem ht
  exact Nat.sInf_mem hlen

theorem canonical_keys_injective (G : Graph) (h : Valid G) (hc : ChildCondition G 1)
    (u v : ℕ) (hu : u ∈ G.nodes) (hv : v ∈ G.nodes) (he : key G u = key G v) : u = v := by
  have h₁ := key_has_address (address_exists G h hc u hu)
  have h₂ := key_has_address (address_exists G h hc v hv)
  rw [← he] at h₂
  exact address_unique G h u v _ _ hu hv h₁ h₂

theorem arcs_from_keys (G : Graph) (h : Valid G) (hc : ChildCondition G 1)
    (u v : ℕ) (hu : u ∈ G.nodes) (hv : v ∈ G.nodes) :
    (key G u, key G v) ∈ (keyCode G).2 ↔ arc G u v := by
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    have h₁ := canonical_keys_injective G h hc u x hu hx (congrArg Prod.fst hxy)
    have h₂ := canonical_keys_injective G h hc v y hv (Finset.mem_filter.mp hy).1
      (congrArg Prod.snd hxy)
    subst x
    subst y
    exact (Finset.mem_filter.mp hy).2
  · intro huv
    exact ⟨u, hu, v, Finset.mem_filter.mpr ⟨hv, huv⟩, rfl⟩

theorem labels_from_keys (G : Graph) (h : Valid G) (hc : ChildCondition G 1)
    (u : ℕ) (hu : u ∈ G.nodes) :
    G.label u = if (key G u).2 = 0 then some (key G u).1 else none := by
  have ha := key_has_address (address_exists G h hc u hu)
  cases hn : (key G u).2 with
  | zero =>
    rw [hn] at ha
    simpa [hn] using (show G.label u = some (key G u).1 from ha)
  | succ r =>
    rw [hn] at ha
    obtain ⟨v, hv, _, _⟩ := ha
    have hs : children G u ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr ⟨v, hv⟩
    cases hl : G.label u with
    | none => rfl
    | some a =>
      have hh : (G.label u).isSome = true := by simp [hl]
      exact False.elim (hs ((h.2.2.1 u hu).mp hh))

end SubnetworkDistance
