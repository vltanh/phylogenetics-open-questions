module

public import LeafBudget.Assembly
public import LeafBudget.Hierarchy

@[expose] public section
namespace LeafBudget
noncomputable section
attribute [local instance] Classical.propDecidable
open Finset

variable {U V S A B C X Y : Labels} {H K G : Family}

theorem full_pad (h : TreeOn S H) : Full S (insert ∅ H) := by
  rcases h with ⟨_, r, leaf, sub, nest⟩
  refine ⟨mem_insert_self _ _, mem_insert_of_mem r, fun x hx =>
    mem_insert_of_mem (leaf x hx), ?_, ?_⟩
  · intro X hx
    rcases mem_insert.mp hx with rfl | hx
    · exact empty_subset _
    · exact (sub X hx).2
  · intro X hx Y hy
    rcases mem_insert.mp hx with rfl | hx
    · exact Or.inl (empty_subset _)
    rcases mem_insert.mp hy with rfl | hy
    · exact Or.inr (Or.inl (empty_subset _))
    exact nest _ hx _ hy

theorem full_strip (h : Full S H) (hs : S.Nonempty) : TreeOn S (H.erase ∅) := by
  refine ⟨hs, mem_erase.mpr ⟨hs.ne_empty, h.root⟩,
    fun x hx => mem_erase.mpr ⟨(singleton_nonempty _).ne_empty, h.leaves x hx⟩, ?_, ?_⟩
  · intro X hx
    exact ⟨ne_empty_iff_nonempty.mp (mem_erase.mp hx).1, h.sub X (mem_erase.mp hx).2⟩
  · exact fun X hx Y hy => h.nest X (mem_erase.mp hx).2 Y (mem_erase.mp hy).2

theorem full_trace (h : Full S H) (a : A ⊆ S) : Full A (trace H A) := by
  refine ⟨mem_image.mpr ⟨∅, h.nil, empty_inter _⟩,
    mem_image.mpr ⟨S, h.root, inter_eq_right.mpr a⟩, ?_, ?_, ?_⟩
  · intro x hx
    exact mem_image.mpr ⟨{x}, h.leaves x (a hx),
      inter_eq_left.mpr (singleton_subset_iff.mpr hx)⟩
  · intro X hx
    obtain ⟨Y, _, rfl⟩ := mem_image.mp hx
    exact inter_subset_right
  · intro X hx Y hy
    obtain ⟨P, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨Q, hq, rfl⟩ := mem_image.mp hy
    rcases h.nest _ hp _ hq with sub | sub | dis
    · exact Or.inl (inter_subset_inter sub Subset.rfl)
    · exact Or.inr (Or.inl (inter_subset_inter sub Subset.rfl))
    · exact Or.inr (Or.inr (dis.mono inter_subset_left inter_subset_left))

theorem trace_twice (H : Family) (a : A ⊆ S) : trace (trace H S) A = trace H A := by
  simp [trace, image_image, inter_assoc, inter_eq_right.mpr a, Function.comp_def]

theorem traces_chain (h : Full S H) (a : A ∈ H) (b : B ∈ H)
    (e : A ∩ C = B ∩ C) (ne : (A ∩ C).Nonempty) : A ⊆ B ∨ B ⊆ A := by
  rcases h.nest _ a _ b with s | s | d
  · exact Or.inl s
  · exact Or.inr s
  · obtain ⟨x, hx⟩ := ne
    have hb : x ∈ B ∩ C := e ▸ hx
    exact (disjoint_left.mp d (mem_inter.mp hx).1 (mem_inter.mp hb).1).elim

theorem extrema (h : Full S H) (ht : X ∈ trace H C) (hx : X.Nonempty) :
    (∃ A ∈ H, A ∩ C = X ∧ Highest H C A) ∧
      (∃ A ∈ H, A ∩ C = X ∧ Lowest H C A) := by
  let F := H.filter fun A => A ∩ C = X
  obtain ⟨Y, hy, he⟩ := mem_image.mp ht
  have hn : F.Nonempty := ⟨Y, mem_filter.mpr ⟨hy, he⟩⟩
  constructor
  · obtain ⟨A, ha, high⟩ := exists_max_image F card hn
    obtain ⟨hu, eq⟩ := mem_filter.mp ha
    refine ⟨_, hu, eq, ?_⟩
    intro B hb eb
    rcases traces_chain h hb hu eb (by rwa [eb, eq]) with sub | sub
    · exact sub
    · exact (eq_of_subset_of_card_le sub (high B (mem_filter.mpr ⟨hb, eb.trans eq⟩))).symm.subset
  · obtain ⟨A, ha, low⟩ := exists_min_image F card hn
    obtain ⟨hu, eq⟩ := mem_filter.mp ha
    refine ⟨_, hu, eq, ?_⟩
    intro B hb eb
    rcases traces_chain h hb hu eb (by rwa [eb, eq]) with sub | sub
    · exact (eq_of_subset_of_card_le sub (low B (mem_filter.mpr ⟨hb, eb.trans eq⟩))).symm.subset
    · exact sub

theorem paired_mem : X ∈ splice H K C ↔ ∃ A B, Paired H K C A B ∧ A ∪ B = X := by
  constructor
  · intro hx
    obtain ⟨⟨A, B⟩, h, e⟩ := mem_image.mp hx
    exact ⟨A, B, (mem_filter.mp h).2, e⟩
  · rintro ⟨A, B, hp, rfl⟩
    exact mem_image.mpr ⟨(A, B), mem_filter.mpr
      ⟨mem_product.mpr ⟨hp.left, hp.right⟩, hp⟩, rfl⟩

theorem paired_sides (h : Full U H) (k : Full V K)
    (p : Paired H K (U ∩ V) A B) : (A ∪ B) ∩ U = A ∧ (A ∪ B) ∩ V = B := by
  have a := h.sub A p.left
  have b := k.sub B p.right
  have e := p.overlap
  constructor
  · ext x
    simp only [mem_inter, mem_union]
    have z := (Finset.ext_iff.mp e x)
    simp only [mem_inter] at z
    exact ⟨fun ⟨u, v⟩ => u.elim id (fun w => (z.mpr ⟨w, v, b w⟩).1),
      fun u => ⟨Or.inl u, a u⟩⟩
  · ext x
    simp only [mem_inter, mem_union]
    have z := (Finset.ext_iff.mp e x)
    simp only [mem_inter] at z
    exact ⟨fun ⟨u, v⟩ => u.elim (fun w => (z.mp ⟨w, a w, v⟩).1) id,
      fun u => ⟨Or.inr u, b u⟩⟩

theorem paired_cross (p : Paired H K C A B) (q : Paired H K C X Y)
    (a : A ⊆ X) (b : Y ⊆ B) : X ⊆ A ∨ B ⊆ Y ∨ (A = ∅ ∧ Y = ∅) := by
  have eq : A ∩ C = X ∩ C := by
    apply Subset.antisymm (inter_subset_inter a Subset.rfl)
    rw [p.overlap, q.overlap]
    exact inter_subset_inter b Subset.rfl
  rcases (A ∩ C).eq_empty_or_nonempty with e | ne
  · rcases p.free e with rfl | rfl
    · rcases q.free (eq.symm.trans e) with rfl | rfl
      · exact Or.inl (empty_subset _)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl (empty_subset _))
  · rcases p.align ne with top | bot
    · exact Or.inl (top _ q.left eq.symm)
    · exact Or.inr (Or.inl (bot _ q.right (q.overlap.symm.trans (eq.symm.trans p.overlap))))

theorem paired_dis (p : Paired H K C A B) (q : Paired H K C X Y)
    (a : A ⊆ X) (b : Disjoint B Y) : A = ∅ ∨ B = ∅ := by
  apply p.free
  apply eq_empty_of_forall_notMem
  intro x hx
  have z := inter_subset_inter a (Subset.rfl : C ⊆ C) hx
  rw [p.overlap] at hx
  rw [q.overlap] at z
  exact disjoint_left.mp b (mem_inter.mp hx).1 (mem_inter.mp z).1

theorem paired_dis' (p : Paired H K C A B) (q : Paired H K C X Y)
    (a : Disjoint A X) (b : B ⊆ Y) : A = ∅ ∨ B = ∅ := by
  apply p.free
  apply eq_empty_of_forall_notMem
  intro x hx
  have z := (mem_inter.mp hx).1
  rw [p.overlap] at hx
  have y := inter_subset_inter b (Subset.rfl : C ⊆ C) hx
  rw [← q.overlap] at y
  exact disjoint_left.mp a z (mem_inter.mp y).1

theorem splice_laminar (h : Full U H) (k : Full V K) : Laminar (splice H K (U ∩ V)) := by
  intro P hp Q hq
  obtain ⟨A, B, p, rfl⟩ := paired_mem.mp hp
  obtain ⟨X, Y, q, rfl⟩ := paired_mem.mp hq
  have dis (a : Disjoint A X) (b : Disjoint B Y) : Disjoint (A ∪ B) (X ∪ Y) := by
    apply disjoint_left.mpr
    intro x hx hy
    have sides' := paired_sides h k q
    rcases mem_union.mp hx with u | v
    · have m := h.sub _ p.left u
      exact disjoint_left.mp a u (sides'.1 ▸ mem_inter.mpr ⟨hy, m⟩)
    · have m := k.sub _ p.right v
      exact disjoint_left.mp b v (sides'.2 ▸ mem_inter.mpr ⟨hy, m⟩)
  rcases h.nest _ p.left _ q.left with a | a | a <;>
    rcases k.nest _ p.right _ q.right with b | b | b
  · exact Or.inl (union_subset_union a b)
  · rcases paired_cross p q a b with e | e | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl (union_subset_union e b))
    · exact Or.inl (union_subset_union a e)
    · exact Or.inr (Or.inr (dis (by simp) (by simp)))
  · rcases paired_dis p q a b with rfl | rfl
    · exact Or.inr (Or.inr (dis (by simp) b))
    · exact Or.inl (union_subset_union a (empty_subset _))
  · rcases paired_cross q p a b with e | e | ⟨rfl, rfl⟩
    · exact Or.inl (union_subset_union e b)
    · exact Or.inr (Or.inl (union_subset_union a e))
    · exact Or.inr (Or.inr (dis (by simp) (by simp)))
  · exact Or.inr (Or.inl (union_subset_union a b))
  · rcases paired_dis q p a b.symm with rfl | rfl
    · exact Or.inr (Or.inr (dis (by simp) b))
    · exact Or.inr (Or.inl (union_subset_union a (empty_subset _)))
  · rcases paired_dis' p q a b with rfl | rfl
    · exact Or.inl (union_subset_union (empty_subset _) b)
    · exact Or.inr (Or.inr (dis a (by simp)))
  · rcases paired_dis' q p a.symm b with rfl | rfl
    · exact Or.inr (Or.inl (union_subset_union (empty_subset _) b))
    · exact Or.inr (Or.inr (dis a (by simp)))
  · exact Or.inr (Or.inr (dis a b))

theorem left_match (_h : Full U H) (k : Full V K) (e : trace H C = trace K C)
    (a : A ∈ H) : ∃ B, Paired H K C A B := by
  rcases (A ∩ C).eq_empty_or_nonempty with eq | ne
  · exact ⟨∅, a, k.nil, by simp [eq], fun _ => Or.inr rfl,
      fun n => (n.ne_empty eq).elim⟩
  · have ta : A ∩ C ∈ trace K C := by rw [← e]; exact mem_image_of_mem _ a
    obtain ⟨B, b, eq, low⟩ := (extrema k ta ne).2
    exact ⟨B, a, b, eq.symm, fun emp => (ne.ne_empty emp).elim, fun _ => Or.inr low⟩

theorem right_match (h : Full U H) (_k : Full V K) (e : trace H C = trace K C)
    (b : B ∈ K) : ∃ A, Paired H K C A B := by
  rcases (B ∩ C).eq_empty_or_nonempty with eq | ne
  · exact ⟨∅, h.nil, b, by simp [eq], fun _ => Or.inl rfl, by simp⟩
  · have tb : B ∩ C ∈ trace H C := by rw [e]; exact mem_image_of_mem _ b
    obtain ⟨A, a, eq, high⟩ := (extrema h tb ne).1
    exact ⟨A, a, b, eq, fun emp => (ne.ne_empty (eq.symm.trans emp)).elim,
      fun _ => Or.inl high⟩

theorem fill_full (s : ∀ A ∈ H, A ⊆ U) (hl : Laminar H) :
    Full U (insert ∅ (complete U H)) := by
  rcases U.eq_empty_or_nonempty with rfl | ne
  · have e : insert (∅ : Labels) (complete ∅ H) = {∅} := by
      ext X
      simp only [complete, mem_insert, mem_union, image_empty, notMem_empty,
        or_false, mem_singleton]
      exact ⟨fun h => h.elim id (fun z => z.elim id (fun b => subset_empty.mp (s _ b))),
        fun h => Or.inl h⟩
    rw [e]
    exact ⟨by simp, by simp, by simp, by simp, by simp [Laminar]⟩
  · have tree : TreeOn U (complete U (H.erase ∅)) :=
      complete_tree ne (fun X hx => ⟨ne_empty_iff_nonempty.mp (mem_erase.mp hx).1,
        s _ (mem_erase.mp hx).2⟩)
        (fun X hx Y hy => hl _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2)
    have e : insert ∅ (complete U H) = insert ∅ (complete U (H.erase ∅)) := by
      ext X
      by_cases hx : X = ∅ <;> simp [complete, hx]
    rw [e]
    exact full_pad tree

theorem projection (h : Full S H) (a : S ⊆ U) (e : trace G S = H) :
    trace (insert ∅ (complete U G)) S = H := by
  ext X
  constructor
  · intro hx
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hx
    simp only [complete, mem_insert, mem_union, mem_image] at ha
    rcases ha with rfl | rfl | ha | ⟨x, _, rfl⟩
    · simpa using h.nil
    · rw [inter_eq_right.mpr a]
      exact h.root
    · rw [← e]
      exact mem_image_of_mem _ ha
    · by_cases hx : x ∈ S
      · rw [inter_eq_left.mpr (singleton_subset_iff.mpr hx)]
        exact h.leaves x hx
      · rw [disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr hx)]
        exact h.nil
  · intro hx
    rw [← e] at hx
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨A, mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ ha)), rfl⟩

theorem amalgamate (h : Full U H) (k : Full V K)
    (e : trace H (U ∩ V) = trace K (U ∩ V)) :
    ∃ F, Full (U ∪ V) F ∧ trace F U = H ∧ trace F V = K := by
  refine ⟨insert ∅ (complete (U ∪ V) (splice H K (U ∩ V))), ?_, ?_, ?_⟩
  · apply fill_full _ (splice_laminar h k)
    intro P hp
    obtain ⟨A, B, p, rfl⟩ := paired_mem.mp hp
    exact union_subset_union (h.sub _ p.left) (k.sub _ p.right)
  · apply projection h subset_union_left
    ext A
    constructor
    · intro ha
      obtain ⟨P, hp, rfl⟩ := mem_image.mp ha
      obtain ⟨X, Y, p, rfl⟩ := paired_mem.mp hp
      rw [(paired_sides h k p).1]
      exact p.left
    · intro ha
      obtain ⟨B, p⟩ := left_match h k e ha
      exact mem_image.mpr ⟨_, paired_mem.mpr ⟨_, _, p, rfl⟩, (paired_sides h k p).1⟩
  · apply projection k subset_union_right
    ext B
    constructor
    · intro hb
      obtain ⟨P, hp, rfl⟩ := mem_image.mp hb
      obtain ⟨X, Y, p, rfl⟩ := paired_mem.mp hp
      rw [(paired_sides h k p).2]
      exact p.right
    · intro hb
      obtain ⟨A, p⟩ := right_match h k e hb
      exact mem_image.mpr ⟨_, paired_mem.mpr ⟨_, _, p, rfl⟩, (paired_sides h k p).2⟩

end
end LeafBudget
