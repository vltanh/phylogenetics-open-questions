module

public import MDCAnomaly.Clades

@[expose] public section
namespace MDCAnomaly
open MDCAnomaly.Tree

theorem crossing_two (s t g : Tree) (hs : part s g)
    (i j k : ℕ) (hi : i ∈ taxa s) (hi' : i ∈ taxa t)
    (hj : j ∈ taxa s) (hj' : j ∉ taxa t)
    (hk : k ∉ taxa s) (hk' : k ∈ taxa t) (hg : k ∈ taxa g) :
    2 ≤ purePieces g (mask t) := by
  induction g with
  | leaf a =>
    rw [part] at hs
    exact (hk (hs.symm ▸ hg)).elim
  | fork a b ih jh =>
    have h : ¬ taxa (fork a b) ⊆ taxa t := fun e => hj' (e (part_taxa _ _ hs hj))
    rw [pieces_split _ _ _ h]
    rcases hs with rfl | ha | hb
    · exact (hk hg).elim
    · rcases Finset.mem_union.mp hg with hka | hkb
      · have := ih ha hka; omega
      · have := pieces_pos a t i (part_taxa _ _ ha hi) hi'
        have := pieces_pos b t k hkb hk'
        omega
    · rcases Finset.mem_union.mp hg with hka | hkb
      · have := pieces_pos b t i (part_taxa _ _ hb hi) hi'
        have := pieces_pos a t k hka hk'
        omega
      · have := jh hb hkb; omega

theorem crossing_cost (s t g : Tree) (hs : part s g)
    (ht : taxa t ⊆ taxa g) (hc : crosses s t) : 1 ≤ dcCost g t := by
  obtain ⟨⟨i, hi, hi'⟩, ⟨j, hj, hj'⟩, ⟨k, hk', hk⟩⟩ := hc
  have hp := crossing_two _ _ _ hs i j k hi hi' hj hj' hk hk' (ht hk')
  cases t with
  | leaf a =>
    have ei : i = a := by simpa [taxa] using hi'
    have ek : k = a := by simpa [taxa] using hk'
    exact (hk ((ei.trans ek.symm) ▸ hi)).elim
  | fork a b => rw [dc_fork]; omega

private theorem rotates (x y b : Tree)
    (hxy : Disjoint (taxa x) (taxa y))
    (hxb : Disjoint (taxa x) (taxa b))
    (hyb : Disjoint (taxa y) (taxa b)) :
    crosses (fork x y) (fork x b) := by
  obtain ⟨i, hi⟩ := taxa_nonempty x
  obtain ⟨j, hj⟩ := taxa_nonempty y
  obtain ⟨k, hk⟩ := taxa_nonempty b
  refine ⟨⟨i, Finset.mem_union.mpr (.inl hi), Finset.mem_union.mpr (.inl hi)⟩,
    ⟨j, Finset.mem_union.mpr (.inr hj), ?_⟩,
    ⟨k, Finset.mem_union.mpr (.inr hk), ?_⟩⟩
  · exact Finset.disjoint_left.mp (Finset.disjoint_union_right.mpr ⟨hxy.symm, hyb⟩) hj
  · exact Finset.disjoint_left.mp (Finset.disjoint_union_right.mpr
      ⟨hxb.symm, hyb.symm⟩) hk

private theorem cross_congr (x y t u : Tree) (hx : taxa x = taxa t)
    (hy : taxa y = taxa u) (h : crosses x y) : crosses t u := by
  unfold crosses at *
  rwa [← hx, ← hy]

theorem rotation_crosses (x y b : Tree) (h : valid (fork (fork x y) b)) :
    crosses (fork x y) (fork x b) ∧ crosses (fork x y) (fork y b) := by
  obtain ⟨hx, hy⟩ := Finset.disjoint_union_left.mp h.2.2
  refine ⟨rotates x y b h.1.2.2 hx hy, ?_⟩
  exact cross_congr _ _ _ _ (by rw [taxa, taxa, Finset.union_comm]) rfl
    (rotates y x b h.1.2.2.symm hy hx)

theorem nni_crosses (s t : Tree) (hs : valid s) (he : t ∈ nniMoves s) :
    taxa t = taxa s ∧ ∃ a b, part a s ∧ part b t ∧ crosses a b := by
  induction s generalizing t with
  | leaf i => simp [nniMoves] at he
  | fork a b ih jh =>
    simp only [nniMoves, List.mem_append, List.mem_map] at he
    rcases he with ((⟨x, hm, rfl⟩ | ⟨y, hm, rfl⟩) | hl) | hr
    · obtain ⟨hx, c, d, hc, hd, h⟩ := ih x hs.1 hm
      exact ⟨by rw [taxa, taxa, hx], c, d, Or.inr (.inl hc), Or.inr (.inl hd), h⟩
    · obtain ⟨hy, c, d, hc, hd, h⟩ := jh y hs.2.1 hm
      exact ⟨by rw [taxa, taxa, hy], c, d, Or.inr (.inr hc), Or.inr (.inr hd), h⟩
    · cases a with
      | leaf _ => simp at hl
      | fork x y =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        obtain ⟨h1, h2⟩ := rotation_crosses _ _ _ hs
        rcases hl with rfl | rfl
        · exact ⟨by simp only [taxa]; ac_rfl, _, _, Or.inr (.inl (self_part _)),
            Or.inr (.inr (self_part _)), h2⟩
        · exact ⟨by simp only [taxa]; ac_rfl, _, _, Or.inr (.inl (self_part _)),
            Or.inr (.inr (self_part _)), h1⟩
    · cases b with
      | leaf _ => simp at hr
      | fork x y =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        obtain ⟨h1, h2⟩ := rotation_crosses x y a ⟨hs.2.1, hs.1, hs.2.2.symm⟩
        rcases hr with rfl | rfl
        · refine ⟨by simp only [taxa]; ac_rfl, _, _, Or.inr (.inr (self_part _)),
            Or.inr (.inl (self_part _)), ?_⟩
          exact cross_congr _ _ _ _ rfl (by rw [taxa, taxa, Finset.union_comm]) h1
        · refine ⟨by simp only [taxa]; ac_rfl, _, _, Or.inr (.inr (self_part _)),
            Or.inr (.inl (self_part _)), ?_⟩
          exact cross_congr _ _ _ _ rfl (by rw [taxa, taxa, Finset.union_comm]) h2

end MDCAnomaly
