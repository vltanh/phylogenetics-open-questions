module
public import SparseQuest.Maximal

@[expose] public noncomputable section
namespace SparseQuest

private lemma nested_intersect {α : Type*} [DecidableEq α] {T : Finset (Split α)}
    (compat : CompatibleSet T) {A B : Split α} (ha : A ∈ T) (hb : B ∈ T)
    (hin : (A ∩ B).Nonempty) : A ⊆ B ∨ B ⊆ A := by
  by_cases h : A ⊆ B
  · exact Or.inl h
  right
  by_contra h'
  exact compat A ha B hb ⟨Finset.sdiff_nonempty.mpr h, Finset.sdiff_nonempty.mpr h', hin⟩

private lemma unresolved_closed {α : Type*} [DecidableEq α] {V : Finset α} {r : α}
    {T : Finset (Split α)} (binary : BinarySystem V r T) {q : Finset α}
    (four : q.card = 4) (anchor : r ∈ q)
    (unresolved : ¬ ∃ u : Resolution α, Displays T (q, u)) {A : Split α} (ha : A ∈ T)
    {x y z : α} (hx : x ∈ q) (hy : y ∈ q) (hz : z ∈ q) (xy : x ≠ y) (zr : z ≠ r)
    (xa : x ∈ A) (ya : y ∈ A) : z ∈ A := by
  by_contra za
  have left : 1 < (A ∩ q).card := Finset.one_lt_card.mpr
    ⟨x, Finset.mem_inter.mpr ⟨xa, hx⟩, y, Finset.mem_inter.mpr ⟨ya, hy⟩, xy⟩
  have right : 1 < (q \ A).card := Finset.one_lt_card.mpr
    ⟨z, Finset.mem_sdiff.mpr ⟨hz, za⟩, r,
      Finset.mem_sdiff.mpr ⟨anchor, (binary.1 A ha).2.1⟩, zr⟩
  have size := Finset.card_inter_add_card_sdiff q A
  rw [Finset.inter_comm] at size
  apply unresolved
  refine ⟨{A ∩ q, q \ A}, A, ha, ?_⟩
  exact ite_eq_left (by change (A ∩ q).card = 2 ∧ (q \ A).card = 2; omega)

private lemma compatible_insert {α : Type*} [DecidableEq α] {T : Finset (Split α)}
    (compat : CompatibleSet T) (D : Split α) (hd : ∀ A ∈ T, ¬ Conflict A D) :
    CompatibleSet (insert D T) := by
  intro A insertedA B insertedB cross
  rcases Finset.mem_insert.mp insertedA with rfl | ha
  · rcases Finset.mem_insert.mp insertedB with rfl | hb
    · exact (Finset.sdiff_nonempty.mp cross.1) (Finset.Subset.refl _)
    · exact hd B hb ⟨cross.2.1, cross.1, by rw [Finset.inter_comm]; exact cross.2.2⟩
  · rcases Finset.mem_insert.mp insertedB with rfl | hb
    · exact hd A ha cross
    · exact compat A ha B hb cross

theorem anchoredResolution {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (T : Finset (Split α)) (binary : BinarySystem V r T) (q : Finset α)
    (sub : q ⊆ V) (four : q.card = 4) (anchor : r ∈ q) :
    ∃ u : Resolution α, Displays T (q, u) := by
  classical
  by_contra unresolved
  obtain ⟨a, b, c, ab, ac, bc, triple⟩ := Finset.card_eq_three.mp
    (show (q.erase r).card = 3 by rw [Finset.card_erase_of_mem anchor, four])
  obtain ⟨ar, aq⟩ := Finset.mem_erase.mp (show a ∈ q.erase r by rw [triple]; simp)
  obtain ⟨br, bq⟩ := Finset.mem_erase.mp (show b ∈ q.erase r by rw [triple]; simp)
  obtain ⟨cr, cq⟩ := Finset.mem_erase.mp (show c ∈ q.erase r by rw [triple]; simp)
  let D := V.filter fun x => x = a ∨ x = b ∨
    ∃ C ∈ T, c ∉ C ∧ (a ∈ C ∨ b ∈ C) ∧ x ∈ C
  have ad : a ∈ D := Finset.mem_filter.mpr ⟨sub aq, Or.inl rfl⟩
  have bd : b ∈ D := Finset.mem_filter.mpr ⟨sub bq, Or.inr (Or.inl rfl)⟩
  have cd : c ∉ D := by
    intro h
    rcases (Finset.mem_filter.mp h).2 with eq | eq | ⟨C, _, miss, _, mem⟩
    · exact ac eq.symm
    · exact bc eq.symm
    · exact miss mem
  have rd : r ∉ D := by
    intro h
    rcases (Finset.mem_filter.mp h).2 with eq | eq | ⟨C, hc, _, _, mem⟩
    · exact ar eq.symm
    · exact br eq.symm
    · exact (binary.1 C hc).2.1 mem
  have valid : ValidSplit V r D :=
    ⟨Finset.filter_subset _ _, rd, Finset.one_lt_card.mpr ⟨a, ad, b, bd, ab⟩,
      Finset.one_lt_card.mpr ⟨c, Finset.mem_sdiff.mpr ⟨sub cq, cd⟩,
        r, Finset.mem_sdiff.mpr ⟨sub anchor, rd⟩, cr⟩⟩
  have inside (C : Split α) (hc : C ∈ T) (miss : c ∉ C) (hit : a ∈ C ∨ b ∈ C) : C ⊆ D :=
    fun x hx => Finset.mem_filter.mpr
      ⟨(binary.1 C hc).1 hx, Or.inr (Or.inr ⟨C, hc, miss, hit, hx⟩)⟩
  have compatible : CompatibleSet (insert D T) := by
    apply compatible_insert binary.2.1
    intro A ha cross
    have outside := Finset.sdiff_nonempty.mp cross.1
    have hit : a ∈ A ∨ b ∈ A := by
      obtain ⟨x, hx⟩ := cross.2.2
      obtain ⟨xa, xd⟩ := Finset.mem_inter.mp hx
      rcases (Finset.mem_filter.mp xd).2 with rfl | rfl | ⟨C, hc, miss, h, xc⟩
      · exact Or.inl xa
      · exact Or.inr xa
      rcases nested_intersect binary.2.1 ha hc ⟨x, Finset.mem_inter.mpr ⟨xa, xc⟩⟩ with l | r'
      · exact (outside (l.trans (inside C hc miss h))).elim
      · exact h.imp (fun z => r' z) (fun z => r' z)
    have ca : c ∈ A := by
      by_contra miss
      exact outside (inside A ha miss hit)
    have both : a ∈ A ∧ b ∈ A := by
      rcases hit with aa | ba
      · exact ⟨aa, unresolved_closed binary four anchor unresolved ha aq cq bq ac br aa ca⟩
      · exact ⟨unresolved_closed binary four anchor unresolved ha bq cq aq bc ar ba ca, ba⟩
    apply Finset.sdiff_nonempty.mp cross.2.1
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with rfl | rfl | ⟨C, hc, miss, h, xc⟩
    · exact both.1
    · exact both.2
    have meet : (A ∩ C).Nonempty := by
      rcases h with h | h
      · exact ⟨a, Finset.mem_inter.mpr ⟨both.1, h⟩⟩
      · exact ⟨b, Finset.mem_inter.mpr ⟨both.2, h⟩⟩
    rcases nested_intersect binary.2.1 ha hc meet with l | r'
    · exact (miss (l ca)).elim
    · exact r' xc
  have eq := binaryMaximal V r T (insert D T) (sub anchor)
    (four ▸ Finset.card_le_card sub) binary (Finset.subset_insert _ _) compatible
    (fun A ha => (Finset.mem_insert.mp ha).elim (fun e => e.symm ▸ valid) (binary.1 A))
  have mem : D ∈ T := eq ▸ Finset.mem_insert_self D T
  exact cd (unresolved_closed binary four anchor unresolved mem aq bq cq ab cr ad bd)

end SparseQuest
