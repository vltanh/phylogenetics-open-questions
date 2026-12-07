module

public import CubePadding.Defs

public section

open Finset Relation

namespace CubePadding

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private theorem toggle_ne {a : α} {x y : Word α} (h : Toggle a x y) : x ≠ y := by
  intro e
  subst y
  by_cases m : a ∈ x
  · exact h.1.mp m m
  · exact m (h.1.mpr m)

private theorem toggle_unique {a b : α} {x y : Word α} (ha : Toggle a x y)
    (hb : Toggle b x y) : a = b := by
  by_contra ne
  have eq := hb.2 a ne
  by_cases m : a ∈ x
  · exact ha.1.mp m (eq.mp m)
  · exact m (ha.1.mpr (fun my => m (eq.mpr my)))

private def projectEdge (e : ProductWord α β × ProductWord α β) : Word α × Word α :=
  (e.1.1, e.2.1)

private def oldEdges (E : EdgeSet (ProductWord α β)) := E.filter fun e => e.1.2 = e.2.2

private def freshEdges (E : EdgeSet (ProductWord α β)) := E.filter fun e => e.1.2 ≠ e.2.2

private theorem project_reach {E : EdgeSet (ProductWord α β)}
    (valid : ∀ e ∈ E, ProductEdge e.1 e.2) {x y : ProductWord α β} (h : Reach E x y) :
    Reach ((oldEdges E).image projectEdge) x.1 y.1 := by
  induction h with
  | refl => exact .refl
  | @tail u v path step ih =>
    rcases step with forward | backward
    · rcases valid (u, v) forward with ⟨_, same⟩ | ⟨same, _⟩
      · exact ih.tail (Or.inl (mem_image_of_mem projectEdge (mem_filter.mpr ⟨forward, same⟩)))
      · rwa [← same]
    · rcases valid (v, u) backward with ⟨_, same⟩ | ⟨same, _⟩
      · exact ih.tail (Or.inr (mem_image_of_mem projectEdge (mem_filter.mpr ⟨backward, same⟩)))
      · rwa [same]

omit [DecidableEq α] [DecidableEq β] in
private theorem path_member_preserved {E : EdgeSet (ProductWord α β)} {b : β}
    (same : ∀ e ∈ E, (b ∈ e.1.2 ↔ b ∈ e.2.2)) {x y : ProductWord α β}
    (path : Reach E x y) : (b ∈ x.2 ↔ b ∈ y.2) := by
  induction path with
  | refl => rfl
  | @tail u v path step ih =>
    rcases step with h | h
    · exact ih.trans (same (u, v) h)
    · exact ih.trans (same (v, u) h).symm

omit [DecidableEq α] in
private theorem fresh_edge {E : EdgeSet (ProductWord α β)}
    (valid : ∀ e ∈ E, ProductEdge e.1 e.2) {b : β}
    (reach : Reach E (productRoot α β) (freshWord α b)) :
    ∃ e ∈ freshEdges E, Toggle b e.1.2 e.2.2 := by
  by_contra absent
  have preserves : ∀ e ∈ E, (b ∈ e.1.2 ↔ b ∈ e.2.2) := by
    intro e he
    rcases valid e he with ⟨_, eq⟩ | ⟨_, a, change⟩
    · exact eq ▸ Iff.rfl
    · have ne : b ≠ a := by
        intro h
        subst a
        exact absent ⟨e, mem_filter.mpr ⟨he, toggle_ne change⟩, change⟩
      exact change.2 b ne
  have eq := path_member_preserved preserves reach
  simp [productRoot, freshWord] at eq

variable [Fintype β]

omit [DecidableEq α] in
private theorem freshEdges_card {E : EdgeSet (ProductWord α β)}
    (valid : ∀ e ∈ E, ProductEdge e.1 e.2)
    (reach : ∀ b : β, Reach E (productRoot α β) (freshWord α b)) :
    Fintype.card β ≤ (freshEdges E).card := by
  classical
  choose chosen spec using fun b => fresh_edge valid (reach b)
  have maps : Set.MapsTo chosen (↑(univ : Finset β)) (↑(freshEdges E)) := fun b _ =>
    (spec b).1
  have inj : Set.InjOn chosen (↑(univ : Finset β)) := by
    intro b _ c _ eq
    exact toggle_unique (spec b).2 (eq ▸ (spec c).2)
  simpa using card_le_card_of_injOn chosen maps inj

theorem project_spanning {T : Finset (Word α)} {E : EdgeSet (ProductWord α β)}
    (span : Spans ProductEdge (productRoot α β) (pad T) E) :
    ∃ F : EdgeSet (Word α), Spans UnitEdge ∅ T F ∧
      F.card + Fintype.card β ≤ E.card := by
  refine ⟨(oldEdges E).image projectEdge, ⟨?_, ?_⟩, ?_⟩
  · intro e mem
    obtain ⟨p, hp, rfl⟩ := mem_image.mp mem
    have data := mem_filter.mp hp
    rcases span.1 p data.1 with h | ⟨_, a, h⟩
    · exact h.1
    · exact (toggle_ne h data.2).elim
  · intro t ht
    have ht' : liftWord β t ∈ pad (β := β) T :=
      mem_union_left _ (mem_image_of_mem (liftWord β) ht)
    exact project_reach span.1 (span.2 _ ht')
  · have fresh (b : β) : Reach E (productRoot α β) (freshWord α b) :=
      span.2 _ (mem_union_right _ (mem_image_of_mem (freshWord α) (mem_univ b)))
    calc
      ((oldEdges E).image projectEdge).card + Fintype.card β ≤
          (oldEdges E).card + (freshEdges E).card :=
        Nat.add_le_add card_image_le (freshEdges_card span.1 fresh)
      _ = E.card := card_filter_add_card_filter_not _

private def liftEdge (β : Type*) (e : Word α × Word α) :
    ProductWord α β × ProductWord α β := (liftWord β e.1, liftWord β e.2)

private def spoke (α : Type*) (b : β) : ProductWord α β × ProductWord α β :=
  (productRoot α β, freshWord α b)

omit [Fintype β] in
private theorem lift_reach {F : EdgeSet (Word α)} {x y : Word α} (path : Reach F x y)
    {E : EdgeSet (ProductWord α β)} (includeLift : F.image (liftEdge β) ⊆ E) :
    Reach E (liftWord β x) (liftWord β y) := by
  induction path with
  | refl => exact .refl
  | @tail u v path link ih =>
    rcases link with h | h
    · exact ih.tail (Or.inl (includeLift (mem_image_of_mem (liftEdge β) h)))
    · exact ih.tail (Or.inr (includeLift (mem_image_of_mem (liftEdge β) h)))

theorem extend_spanning {T : Finset (Word α)} {F : EdgeSet (Word α)}
    (span : Spans UnitEdge ∅ T F) :
    ∃ E : EdgeSet (ProductWord α β), Spans ProductEdge (productRoot α β) (pad T) E ∧
      E.card ≤ F.card + Fintype.card β := by
  let L := F.image (liftEdge β)
  let S := (univ : Finset β).image (spoke α)
  refine ⟨L ∪ S, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    rcases mem_union.mp he with left | right
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp left
      exact Or.inl ⟨span.1 x hx, rfl⟩
    · obtain ⟨b, _, rfl⟩ := mem_image.mp right
      exact Or.inr ⟨rfl, b, by simp [spoke, productRoot, freshWord, Toggle]⟩
  · intro t ht
    rcases mem_union.mp ht with left | right
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp left
      exact lift_reach (span.2 x hx) subset_union_left
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp right
      exact ReflTransGen.single (Or.inl (mem_union_right _ (mem_image_of_mem (spoke α) hb)))
  · calc
      (L ∪ S).card ≤ L.card + S.card := card_union_le _ _
      _ ≤ F.card + Fintype.card β :=
        Nat.add_le_add card_image_le (by simpa using card_image_le (f := spoke α) (s := univ))

theorem spanning_budget_iff (T : Finset (Word α)) (n : ℕ) :
    (∃ E : EdgeSet (ProductWord α β), Spans ProductEdge (productRoot α β) (pad T) E ∧
      E.card ≤ n + Fintype.card β) ↔
    (∃ F : EdgeSet (Word α), Spans UnitEdge ∅ T F ∧ F.card ≤ n) := by
  constructor
  · rintro ⟨E, span, cost⟩
    obtain ⟨F, spans, lower⟩ := project_spanning span
    exact ⟨F, spans, Nat.le_of_add_le_add_right (lower.trans cost)⟩
  · rintro ⟨F, span, cost⟩
    obtain ⟨E, spans, upper⟩ := extend_spanning (β := β) span
    exact ⟨E, spans, upper.trans (Nat.add_le_add_right cost _)⟩

theorem optimal_padding_excess [Fintype α] {T : Finset (Word α)} {F : EdgeSet (Word α)}
    (span : Spans UnitEdge ∅ T F)
    (optimal : ∀ G : EdgeSet (Word α), Spans UnitEdge ∅ T G → F.card ≤ G.card) :
    ∃ E : EdgeSet (ProductWord α β), Spans ProductEdge (productRoot α β) (pad T) E ∧
      (∀ H : EdgeSet (ProductWord α β),
        Spans ProductEdge (productRoot α β) (pad T) H → E.card ≤ H.card) ∧
      E.card = F.card + Fintype.card β ∧
      E.card - (Fintype.card α + Fintype.card β) = F.card - Fintype.card α := by
  obtain ⟨E, spans, upper⟩ := extend_spanning (β := β) span
  have bound (H : EdgeSet (ProductWord α β))
      (h : Spans ProductEdge (productRoot α β) (pad T) H) :
      F.card + Fintype.card β ≤ H.card := by
    obtain ⟨G, spans', lower⟩ := project_spanning h
    exact (Nat.add_le_add_right (optimal G spans') _).trans lower
  have cost := le_antisymm upper (bound E spans)
  exact ⟨E, spans, fun H h => upper.trans (bound H h), cost, by rw [cost, Nat.add_sub_add_right]⟩

theorem padded_coordinates_vary (T : Finset (Word α)) (root : ∅ ∈ T)
    (vary : ∀ a : α, ∃ x ∈ T, a ∈ x) :
    productRoot α β ∈ pad T ∧
      (∀ a : α, ∃ x ∈ pad (β := β) T, a ∈ x.1) ∧
      (∀ b : β, ∃ x ∈ pad (β := β) T, b ∈ x.2) := by
  refine ⟨mem_union_left _ (mem_image_of_mem (liftWord β) root), ?_, ?_⟩
  · intro a
    obtain ⟨x, hx, ha⟩ := vary a
    exact ⟨liftWord β x, mem_union_left _ (mem_image_of_mem (liftWord β) hx), ha⟩
  · intro b
    refine ⟨freshWord α b, mem_union_right _ (mem_image_of_mem (freshWord α) (mem_univ b)), ?_⟩
    simp [freshWord]

theorem padded_radius_two (T : Finset (Word α)) (radius : ∀ x ∈ T, x.card ≤ 2) :
    ∀ x ∈ pad (β := β) T, x.1.card + x.2.card ≤ 2 := by
  intro x hx
  rcases mem_union.mp hx with left | right
  · obtain ⟨t, ht, rfl⟩ := mem_image.mp left
    simpa [liftWord] using radius t ht
  · obtain ⟨b, _, rfl⟩ := mem_image.mp right
    simp [freshWord]

end CubePadding
