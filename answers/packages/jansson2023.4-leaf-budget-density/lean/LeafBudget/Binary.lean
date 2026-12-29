module

public import LeafBudget.Assembly
public import LeafBudget.Hierarchy

@[expose] public section
namespace LeafBudget
noncomputable section
attribute [local instance] Classical.propDecidable
open Finset

variable {U V S A B C X Y : Labels} {H K G : Family}

theorem fork_tree (h : TreeOn A H) (k : TreeOn B K) (d : Disjoint A B) :
    TreeOn (A ∪ B) (fork A B H K) := by
  have sub (C : Labels) (hc : C ∈ H ∪ K) : C.Nonempty ∧ C ⊆ A ∪ B := by
    rcases mem_union.mp hc with a | b
    · have m := h.2.2.2.1 C a
      exact ⟨m.1, m.2.trans subset_union_left⟩
    · have m := k.2.2.2.1 C b
      exact ⟨m.1, m.2.trans subset_union_right⟩
  have ne : (A ∪ B).Nonempty := h.1.mono subset_union_left
  refine ⟨ne, mem_insert_self _ _, ?_, ?_, ?_⟩
  · intro x hx
    apply mem_insert_of_mem
    exact mem_union.mpr ((mem_union.mp hx).imp (h.2.2.1 x) (k.2.2.1 x))
  · intro C hc
    rcases mem_insert.mp hc with rfl | p
    · exact ⟨ne, Subset.rfl⟩
    · exact sub C p
  · intro X hx Y hy
    rcases mem_insert.mp hx with rfl | a
    · rcases mem_insert.mp hy with rfl | b
      · exact Or.inl Subset.rfl
      · exact Or.inr (Or.inl (sub _ b).2)
    rcases mem_insert.mp hy with rfl | b
    · exact Or.inl (sub _ a).2
    rcases mem_union.mp a with x | x <;> rcases mem_union.mp b with y | y
    · exact h.2.2.2.2 _ x _ y
    · exact Or.inr (Or.inr (d.mono (h.2.2.2.1 _ x).2 (k.2.2.2.1 _ y).2))
    · exact Or.inr (Or.inr (d.symm.mono (k.2.2.2.1 _ x).2 (h.2.2.2.1 _ y).2))
    · exact k.2.2.2.2 _ x _ y

theorem support_iff (u : Triplet) :
    support u ⊆ S ↔ u.left ∈ S ∧ u.right ∈ S ∧ u.out ∈ S := by
  simp [support, insert_subset_iff]

theorem fork_display (h : TreeOn A H) (k : TreeOn B K) (d : Disjoint A B)
    (u : Triplet) :
    Displays (A ∪ B) (fork A B H K) u ↔
      Displays A H u ∨ Displays B K u ∨ Cross A B u := by
  constructor
  · rintro ⟨s, C, hc, l, r, o⟩
    rcases mem_insert.mp hc with rfl | c
    · exact (o ((support_iff u).mp s).2.2).elim
    rcases mem_union.mp c with a | b
    · have sub := (h.2.2.2.1 _ a).2
      by_cases m : support u ⊆ A
      · exact Or.inl ⟨m, _, a, l, r, o⟩
      · exact Or.inr (Or.inr ⟨s, m, fun g => disjoint_left.mp d (sub l)
          ((support_iff _).mp g).1, Or.inl ⟨sub l, sub r⟩⟩)
    · have sub := (k.2.2.2.1 _ b).2
      by_cases m : support u ⊆ B
      · exact Or.inr (Or.inl ⟨m, _, b, l, r, o⟩)
      · exact Or.inr (Or.inr ⟨s, fun g => disjoint_left.mp d
          ((support_iff _).mp g).1 (sub l), m, Or.inr ⟨sub l, sub r⟩⟩)
  · rintro (⟨s, X, hx, z⟩ | ⟨s, X, hx, z⟩ | ⟨s, a, b, ⟨l, r⟩ | ⟨l, r⟩⟩)
    · exact ⟨s.trans subset_union_left, X, mem_insert_of_mem (mem_union_left _ hx), z⟩
    · exact ⟨s.trans subset_union_right, X, mem_insert_of_mem (mem_union_right _ hx), z⟩
    · exact ⟨s, A, mem_insert_of_mem (mem_union_left _ h.2.1), l, r,
        fun z => a ((support_iff _).mpr ⟨l, r, z⟩)⟩
    · exact ⟨s, B, mem_insert_of_mem (mem_union_right _ k.2.1), l, r,
        fun z => b ((support_iff _).mpr ⟨l, r, z⟩)⟩

variable {ι : Type*} {I : Finset ι} {t : ι → Triplet} {w : ι → ℚ} {q : ℚ}

theorem fork_score (I : Finset ι) (t : ι → Triplet) (w : ι → ℚ)
    (h : TreeOn A H) (k : TreeOn B K) (d : Disjoint A B) :
    score I t w (A ∪ B) (fork A B H K) =
      score I t w A H + score I t w B K + cutWeight I t w A B := by
  unfold score cutWeight
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [if_congr (fork_display h k d _) rfl rfl]
  have ab (l : Displays A H (t i)) (r : Displays B K (t i)) : False :=
    disjoint_left.mp d ((support_iff _).mp l.1).1 ((support_iff _).mp r.1).1
  by_cases l : Displays A H (t i)
  · have nc : ¬ Cross A B (t i) := fun hc => hc.2.1 l.1
    have nr : ¬ Displays B K (t i) := ab l
    simp [l, nr, nc]
  by_cases r : Displays B K (t i)
  · have nc : ¬ Cross A B (t i) := fun hc => hc.2.2.1 r.1
    simp [l, r, nc]
  simp [l, r]

theorem refine_root (h : TreeOn S H) (hs : 2 ≤ S.card) :
    ∃ A B, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
      H ⊆ fork A B (restrict H A) (restrict H B) := by
  let D := H.filter fun X => X ≠ S
  obtain ⟨x, hx⟩ := h.1
  have ne : ({x} : Labels) ≠ S := by rintro rfl; simp at hs
  have dn : D.Nonempty := ⟨{x}, mem_filter.mpr ⟨h.2.2.1 x hx, ne⟩⟩
  obtain ⟨A, ha, hm⟩ := exists_max_image D card dn
  obtain ⟨ha, hn⟩ := mem_filter.mp ha
  obtain ⟨an, sub⟩ := h.2.2.2.1 A ha
  have bn : (S \ A).Nonempty :=
    sdiff_nonempty.mpr (fun f => hn (Subset.antisymm sub f))
  refine ⟨A, S \ A, an, bn, disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp hb).2 ha), union_sdiff_of_subset sub, ?_⟩
  intro C hc
  by_cases cs : C = S
  · exact mem_insert.mpr (Or.inl (cs.trans (union_sdiff_of_subset sub).symm))
  apply mem_insert_of_mem
  have mem {X : Labels} (a : C ⊆ X) : C ∈ restrict H X :=
    mem_filter.mpr ⟨mem_image.mpr ⟨C, hc, inter_eq_left.mpr a⟩, (h.2.2.2.1 C hc).1⟩
  rcases h.2.2.2.2 C hc A ha with a | a | dis
  · exact mem_union_left _ (mem a)
  · have eq := eq_of_subset_of_card_le a (hm C (mem_filter.mpr ⟨hc, cs⟩))
    exact mem_union_left _ (mem eq.symm.subset)
  · exact mem_union_right _ (mem fun z hz => mem_sdiff.mpr
      ⟨(h.2.2.2.1 C hc).2 hz, disjoint_left.mp dis hz⟩)

theorem score_mono (I : Finset ι) (t : ι → Triplet)
    (hw : ∀ i ∈ I, 0 ≤ w i) (S : Labels) (e : H ⊆ K) :
    score I t w S H ≤ score I t w S K := by
  unfold score
  apply sum_le_sum
  intro i hi
  split
  next h =>
    obtain ⟨m, X, hx, z⟩ := h
    rw [ite_eq_left (show Displays S K (t i) from ⟨m, _, e hx, z⟩)]
  next =>
    split
    · exact hw _ hi
    · exact le_rfl

theorem binary_step (hs : 2 ≤ S.card) (hw : ∀ i ∈ I, 0 ≤ w i) :
    reachable I t w S q ↔ ∃ A B l r,
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
      reachable I t w A l ∧ reachable I t w B r ∧ q ≤ l + r + cutWeight I t w A B := by
  constructor
  · rintro ⟨H, h, le⟩
    obtain ⟨A, B, an, bn, d, rfl, sub⟩ := refine_root h hs
    have a := restriction_tree h an subset_union_left
    have b := restriction_tree h bn subset_union_right
    refine ⟨A, B, _, _, an, bn, d, rfl, ⟨_, a, le_rfl⟩, ⟨_, b, le_rfl⟩, ?_⟩
    rw [← fork_score I t w a b d]
    exact le.trans (score_mono I t hw _ sub)
  · rintro ⟨A, B, l, r, _, _, d, rfl, ⟨H, h, le⟩, ⟨K, k, re⟩, qb⟩
    refine ⟨_, fork_tree h k d, ?_⟩
    rw [fork_score I t w h k d]
    exact qb.trans (add_le_add (add_le_add le re) le_rfl)

theorem binary_leaf (I : Finset ι) (t : ι → Triplet) (w : ι → ℚ)
    (x : ℕ) (q : ℚ) : reachable I t w {x} q ↔ q ≤ 0 := by
  have z (H : Family) : score I t w {x} H = 0 := by
    unfold score
    apply sum_eq_zero
    intro i _
    have no : ¬ Displays {x} H (t i) := by
      rintro ⟨s, C, _, l, _, o⟩
      obtain ⟨a, _, b⟩ := (support_iff _).mp s
      rw [mem_singleton] at a b
      exact o (by rwa [b, ← a])
    exact ite_eq_right no
  constructor
  · rintro ⟨H, _, le⟩
    rwa [z] at le
  · exact fun le => ⟨_, caterpillar_tree (singleton_nonempty x), by rwa [z]⟩

end
end LeafBudget
