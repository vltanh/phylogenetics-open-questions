module

public import OrdinalLCA.Packing

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

variable {n : ℕ} {E : Edges n} {s : Finset (Fin n)} {x v : Fin n}

lemma pool_iff : v ∈ guardPool E s x ↔
    2 ≤ indegree E v ∧ Below E x v ∧
      (∃ u ∈ s, Below E v u ∧ v ≠ u) ∧ ¬ (∀ u ∈ s, Below E v u) := by
  exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

lemma pool_mass (top : Topological E) (anti : separate E s) (h : ∀ a ∈ s, Below E x a)
    (cap : ℕ) (hc : 2 ≤ cap) (degree : ∀ v, indegree E v ≤ cap) :
    guardQuota cap s.card ≤ (guardPool E s x).card := by
  let candidates := univ.filter fun v => Below E x v ∧ ∀ a ∈ s, Below E v a
  have ex : candidates.Nonempty :=
    ⟨x, mem_filter.mpr ⟨mem_univ _, Below.refl _, h⟩⟩
  let z := candidates.min' ex
  obtain ⟨hx, hz⟩ := (mem_filter.mp (min'_mem candidates ex)).2
  have hsub : ((interior E s z ∩ hybrids E).erase z) ⊆ guardPool E s x := by
    intro m hm
    obtain ⟨hne, hm'⟩ := mem_erase.mp hm
    obtain ⟨hi, hh⟩ := mem_inter.mp hm'
    obtain ⟨hms, hzm, a, ha, hma⟩ := mem_interior.mp hi
    have hxm := hx.trans hzm
    refine pool_iff.mpr ⟨(mem_filter.mp hh).2, hxm,
      ⟨a, ha, hma, fun he => hms (he.symm ▸ ha)⟩, fun hall => hne ?_⟩
    exact le_antisymm (hzm.le top) (min'_le candidates m
      (mem_filter.mpr ⟨mem_univ _, hxm, hall⟩))
  have hcard := (erase_bound (interior E s z ∩ hybrids E) z).trans
    (Nat.add_le_add_right (card_le_card hsub) 1)
  exact guard_le hc (((interior_mass top anti hz).trans
    (local_bound cap degree _)).trans (Nat.mul_le_mul_right _ hcard))

lemma disjoint_pool {s' : Finset (Fin n)}
    (below : ∀ a ∈ s, ∀ b ∈ s', Below E b a) :
    Disjoint (guardPool E s x) (guardPool E s' x) := by
  refine disjoint_left.mpr fun m hm hm' => ?_
  obtain ⟨b, hb, hmb, _⟩ := (pool_iff.mp hm').2.2.1
  exact (pool_iff.mp hm).2.2.2 (fun a ha => hmb.trans (below a ha b hb))

lemma tree_tip (top : Topological E) (tree : TreeChild E) (m : Fin n) :
    ∃ t, privateTip E m t := by
  have aux (a : Fin n) (ha : Below E a m)
      (hh : ∀ w, Below E a w → Below E m w ∨ (Below E w m ∧ indegree E w = 1)) :
      ∃ t, privateTip E m t := by
    induction a using (wellFounded_gt (α := Fin n)).induction with
    | h a ih =>
      by_cases ht : outdegree E a = 0
      · exact ⟨a, ht, ha, hh⟩
      obtain ⟨b, hab, hb⟩ := tree a (Nat.pos_of_ne_zero ht)
      have hbm := (Below.edge hab).trans ha
      apply ih b (top a b hab) hbm
      intro w hw
      by_cases he : b = w
      · exact he ▸ Or.inr ⟨hbm, hb⟩
      · exact hh w (hw.lift he hab hb)
  exact aux m (Below.refl _) (fun _ h => .inl h)

lemma pool_not_above (top : Topological E) (anti : separate E s)
    {m : Fin n} (hm : m ∈ guardPool E s x) (a : Fin n) (ha : a ∈ s) :
    ¬ Below E a m := by
  obtain ⟨b, hb, hmb, hne⟩ := (pool_iff.mp hm).2.2.1
  intro ham
  have := anti a ha b hb (ham.trans hmb)
  subst a
  exact hne (hmb.eq ham top)

lemma pool_tip (top : Topological E) (anti : separate E s)
    {m t : Fin n} (hm : m ∈ guardPool E s x) (ht : privateTip E m t) :
    ¬ ∀ a ∈ s, Below E t a := by
  intro hall
  apply (pool_iff.mp hm).2.2.2
  intro a ha
  exact (ht.2.2 a (hall a ha)).resolve_right (fun he =>
    pool_not_above top anti hm a ha he.1)

lemma private_unique (top : Topological E) {a b t : Fin n}
    (ha : 2 ≤ indegree E a) (hb : 2 ≤ indegree E b)
    (ta : privateTip E a t) (tb : privateTip E b t) : a = b := by
  exact ((ta.2.2 b tb.2.1).resolve_right (fun h => by omega)).eq
    ((tb.2.2 a ta.2.1).resolve_right (fun h => by omega)) top

end OrdinalLCA
