import CompressedDCT.SourceBridge

/-! Legality of the raw topology operations in the full enclosing tree.
The rank-swap certificate says precisely that a vertex of rank i+1 has no
child of rank i: under Ranked, its two children must then have roots below i.
No theorem here assumes validity of the output tree. -/
namespace CompressedDCT

theorem ranks_mapRanks {α : Type*} (f : ℕ → ℕ) (t : Shape α) :
    ranks (mapRanks f t) = (ranks t).image f := by
  induction t with
  | leaf a => simp [mapRanks, ranks]
  | fork r x y ihx ihy =>
      simp [mapRanks, ranks, ihx, ihy, Finset.image_union]

theorem bags_mapRanks {α : Type*} (f : ℕ → ℕ) (t : Shape α) :
    rankBag (mapRanks f t) = (rankBag t).map f ∧
    leafBag (mapRanks f t) = leafBag t := by
  induction t with
  | leaf a => simp [mapRanks, rankBag, leafBag]
  | fork r x y ihx ihy =>
      simp [mapRanks, rankBag, leafBag, ihx.1, ihx.2, ihy.1, ihy.2,
        Multiset.map_add]

theorem unique_mapRanks {α : Type*} (f : ℕ → ℕ)
    (hf : Function.Injective f) (t : Shape α) (h : Unique t) :
    Unique (mapRanks f t) := by
  rcases bags_mapRanks f t with ⟨hr, hl⟩
  change (rankBag (mapRanks f t)).Nodup ∧ (leafBag (mapRanks f t)).Nodup
  rw [hr, hl]
  exact ⟨h.1.map hf, h.2⟩

theorem ranked_subtree {α : Type*} {N : ℕ} {s t : Shape α}
    (h : Subtree s t) (ht : Ranked N t) : Ranked N s := by
  revert ht
  induction h with
  | here => intro ht; exact ht
  | left h ih => intro ht; exact ih ht.2.1
  | right h ih => intro ht; exact ih ht.2.2.1

theorem ranks_below_root {α : Type*} {N i : ℕ} (t : Shape α)
    (ht : Ranked N t) (small : RootBelow i t) :
    ∀ q ∈ ranks t, q < i := by
  cases t with
  | leaf a => simp [ranks]
  | fork r x y =>
      intro q hq
      simp only [ranks, Finset.mem_insert] at hq
      rcases hq with rfl | hq
      · exact small
      · exact lt_trans (ht.2.2.2 q hq) small

theorem ranked_mapRanks {α : Type*} {N : ℕ} (f : ℕ → ℕ)
    (bound : ∀ q, q < N → f q < N) (t : Shape α)
    (ht : Ranked N t)
    (order : ∀ r x y, Subtree (.fork r x y) t →
      ∀ q ∈ ranks x ∪ ranks y, f q < f r) :
    Ranked N (mapRanks f t) := by
  revert ht order
  induction t with
  | leaf a => intro ht order; trivial
  | fork r x y ihx ihy =>
      intro ht order
      rcases ht with ⟨hr, hx, hy, hlow⟩
      refine ⟨bound r hr, ihx hx ?_, ihy hy ?_, ?_⟩
      · intro s a b hs q hq
        exact order s a b (Subtree.left hs) q hq
      · intro s a b hs q hq
        exact order s a b (Subtree.right hs) q hq
      · intro q hq
        rw [ranks_mapRanks, ranks_mapRanks, ← Finset.image_union] at hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        exact order r x y Subtree.here p hp

theorem swap_bound {N i q : ℕ} (hi : i + 1 < N) (hq : q < N) :
    Equiv.swap i (i + 1) q < N := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

theorem swap_strict {i q r : ℕ} (hqr : q < r)
    (excluded : ¬(q = i ∧ r = i + 1)) :
    Equiv.swap i (i + 1) q < Equiv.swap i (i + 1) r := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

/-- The predecessor need only be checked against the two immediate children.
This condition is forced when the two consecutive ranks are unrelated. -/
theorem rank_swap_ranked {α : Type*} {N i : ℕ} {t : Shape α}
    (ht : Ranked N t) (hi : i + 1 < N)
    (noedge : ∀ x y, Subtree (.fork (i + 1) x y) t →
      RootBelow i x ∧ RootBelow i y) :
    Ranked N (mapRanks (Equiv.swap i (i + 1)) t) := by
  apply ranked_mapRanks _ (fun q hq => swap_bound hi hq) t ht
  intro r x y hs q hq
  have hr := ranked_subtree hs ht
  apply swap_strict (hr.2.2.2 q hq)
  rintro ⟨eq_q, eq_r⟩
  subst q
  subst r
  rcases noedge x y hs with ⟨hx, hy⟩
  rcases Finset.mem_union.mp hq with hqx | hqy
  · have hbad := ranks_below_root x hr.2.1 hx i hqx
    omega
  · have hbad := ranks_below_root y hr.2.2.1 hy i hqy
    omega

/-- An immediate-parent test supplies the certificate used by rank swapping.
There is no separate ancestry oracle or unproved order-preservation premise. -/
theorem no_child_rank_certificate {α : Type*} {N i : ℕ} {t : Shape α}
    (ht : Ranked N t)
    (nochild : ∀ x y z,
      ¬Subtree (.fork (i + 1) (.fork i x y) z) t ∧
      ¬Subtree (.fork (i + 1) z (.fork i x y)) t) :
    ∀ x y, Subtree (.fork (i + 1) x y) t →
      RootBelow i x ∧ RootBelow i y := by
  intro x y hs
  have hr := ranked_subtree hs ht
  constructor
  · cases x with
    | leaf a => trivial
    | fork r a b =>
        have hlt := hr.2.2.2 r (Finset.mem_union_left _ (by simp [ranks]))
        have hne : r ≠ i := by
          intro heq
          subst r
          exact (nochild a b y).1 hs
        change r < i
        omega
  · cases y with
    | leaf a => trivial
    | fork r a b =>
        have hlt := hr.2.2.2 r (Finset.mem_union_right _ (by simp [ranks]))
        have hne : r ≠ i := by
          intro heq
          subst r
          exact (nochild a b x).2 hs
        change r < i
        omega

/-- An unrelated adjacent rank swap preserves the complete raw-tree validity
predicate, including all ranks, all taxa, and the current clock. -/
theorem rank_swap_dct_valid {α : Type*} {N i : ℕ} {u : Profile}
    {t : Shape α} (h : DCTValid N u t) (hi : i + 1 < N)
    (noedge : ∀ x y, Subtree (.fork (i + 1) x y) t →
      RootBelow i x ∧ RootBelow i y) :
    DCTValid N u (mapRanks (Equiv.swap i (i + 1)) t) := by
  refine ⟨rank_swap_ranked h.1 hi noedge,
    unique_mapRanks _ (Equiv.swap i (i + 1)).injective t h.2.1, ?_, h.2.2.2⟩
  rw [ranks_mapRanks, h.2.2.1]
  ext q
  constructor
  · intro hq
    rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
    exact Finset.mem_range.mpr (swap_bound hi (Finset.mem_range.mp hr))
  · intro hq
    refine Finset.mem_image.mpr ⟨Equiv.swap i (i + 1) q, ?_, ?_⟩
    · exact Finset.mem_range.mpr (swap_bound hi (Finset.mem_range.mp hq))
    · simp

theorem rank_swap_event {α : Type*} {N i : ℕ} {u : Profile}
    {t : Shape α} (h : DCTValid N u t) (hi : i + 1 < N)
    (noedge : ∀ x y, Subtree (.fork (i + 1) x y) t →
      RootBelow i x ∧ RootBelow i y)
    (unit : u (i + 1) = u i + 1) :
    TopologyEvent N u t (mapRanks (Equiv.swap i (i + 1)) t) :=
  TopologyEvent.rank i t h (rank_swap_dct_valid h hi noedge) unit

theorem mem_rankBag {α : Type*} (q : ℕ) (t : Shape α) :
    q ∈ rankBag t ↔ q ∈ ranks t := by
  induction t with
  | leaf a => simp [rankBag, ranks]
  | fork r x y ihx ihy => simp [rankBag, ranks, ihx, ihy, or_assoc]

theorem unique_children {α : Type*} {r : ℕ} {x y : Shape α}
    (h : Unique (.fork r x y)) : Unique x ∧ Unique y := by
  have hr := h.1
  have hl := h.2
  simp only [rankBag] at hr
  simp only [leafBag] at hl
  have hrxy := Multiset.nodup_add.mp hr
  have hrx := (Multiset.nodup_add.mp hrxy.1).2.1
  have hry := hrxy.2.1
  have hlxy := Multiset.nodup_add.mp hl
  exact ⟨⟨hrx, hlxy.1⟩, ⟨hry, hlxy.2.1⟩⟩

/-- The rank uniqueness already required by DCT excludes the crossed rank
from the opposite subtree; it is not an extra NNI assumption. -/
theorem nni_rank_absent {α : Type*} {i : ℕ} {x y z : Shape α}
    (h : Unique (.fork (i + 1) (.fork i x y) z)) :
    i ∉ ranks z := by
  have hr := h.1
  change (({i + 1} + rankBag (.fork i x y)) + rankBag z).Nodup at hr
  have hd := (Multiset.nodup_add.mp hr).2.2
  intro hz
  have hi : i ∈ ({i + 1} : Multiset ℕ) + rankBag (.fork i x y) := by
    simp [rankBag]
  exact Multiset.disjoint_left.mp hd hi ((mem_rankBag i z).mpr hz)

theorem nni_ranks {α : Type*} (i : ℕ) (x y z : Shape α) :
    ranks (.fork (i + 1) (.fork i x y) z) =
      ranks (.fork (i + 1) (.fork i x z) y) := by
  ext q
  simp only [ranks, Finset.mem_insert, Finset.mem_union]
  tauto

theorem ranks_plug_congr {α : Type*} (c : Context α) {s t : Shape α}
    (h : ranks s = ranks t) : ranks (plug c s) = ranks (plug c t) := by
  induction c with
  | hole => exact h
  | left r c y ih => simp only [plug, ranks, ih]
  | right r x c ih => simp only [plug, ranks, ih]

theorem bags_plug_congr {α : Type*} (c : Context α) {s t : Shape α}
    (hr : rankBag s = rankBag t) (hl : leafBag s = leafBag t) :
    rankBag (plug c s) = rankBag (plug c t) ∧
    leafBag (plug c s) = leafBag (plug c t) := by
  induction c with
  | hole => exact ⟨hr, hl⟩
  | left r c y ih => simp only [plug, rankBag, leafBag, ih.1, ih.2, and_self]
  | right r x c ih => simp only [plug, rankBag, leafBag, ih.1, ih.2, and_self]

theorem ranked_plug_inner {α : Type*} {N : ℕ} (c : Context α)
    (s : Shape α) (h : Ranked N (plug c s)) : Ranked N s := by
  revert h
  induction c with
  | hole => intro h; exact h
  | left r c y ih => intro h; exact ih h.2.1
  | right r x c ih => intro h; exact ih h.2.2.1

theorem unique_plug_inner {α : Type*} (c : Context α) (s : Shape α)
    (h : Unique (plug c s)) : Unique s := by
  revert h
  induction c with
  | hole => intro h; exact h
  | left r c y ih => intro h; exact ih (unique_children h).1
  | right r x c ih => intro h; exact ih (unique_children h).2

/-- A ranked replacement with the same rank set remains ranked in any context. -/
theorem ranked_plug_replace {α : Type*} {N : ℕ} (c : Context α)
    {s t : Shape α} (ht : Ranked N t) (hr : ranks s = ranks t)
    (h : Ranked N (plug c s)) : Ranked N (plug c t) := by
  revert h
  induction c with
  | hole => intro h; exact ht
  | left r c y ih =>
      intro h
      refine ⟨h.1, ih h.2.1, h.2.2.1, ?_⟩
      intro q hq
      apply h.2.2.2 q
      rw [ranks_plug_congr c hr]
      exact hq
  | right r x c ih =>
      intro h
      refine ⟨h.1, h.2.1, ih h.2.2.1, ?_⟩
      intro q hq
      apply h.2.2.2 q
      rw [ranks_plug_congr c hr]
      exact hq

/-- The target-directed NNI preserves complete raw DCT validity at any depth. -/
theorem nni_context_dct_valid {α : Type*} {N i : ℕ} {u : Profile}
    (c : Context α) (x y z : Shape α)
    (h : DCTValid N u (plug c (.fork (i + 1) (.fork i x y) z))) :
    DCTValid N u (plug c (.fork (i + 1) (.fork i x z) y)) := by
  have hlocal := ranked_plug_inner c _ h.1
  have hunique := unique_plug_inner c _ h.2.1
  have hr := nni_ranks i x y z
  have hnew := nni_ranked hlocal (nni_rank_absent hunique)
  rcases nni_bags i x y z with ⟨hrb, hlb⟩
  rcases bags_plug_congr c hrb hlb with ⟨hrc, hlc⟩
  refine ⟨ranked_plug_replace c hnew hr h.1, ?_, ?_, h.2.2.2⟩
  · change (rankBag (plug c _)).Nodup ∧ (leafBag (plug c _)).Nodup
    rw [← hrc, ← hlc]
    exact h.2.1
  · rw [← ranks_plug_congr c hr]
    exact h.2.2.1

theorem ranks_subset_plug {α : Type*} (c : Context α) (s : Shape α) :
    ranks s ⊆ ranks (plug c s) := by
  induction c with
  | hole => exact fun q hq => hq
  | left r c y ih =>
      intro q hq
      simp only [plug, ranks, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inl (ih hq))
  | right r x c ih =>
      intro q hq
      simp only [plug, ranks, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inr (ih hq))

/-- A fixed lower-ranked subtree is preserved even when the NNI occurs deep
inside a raw tree; subtrees outside the changed branch are retained as well. -/
theorem nni_context_preserves_lower_subtree {α : Type*} {N i : ℕ}
    (c : Context α) {s x y z : Shape α} (small : RootBelow i s)
    (ht : Ranked N (plug c (.fork (i + 1) (.fork i x y) z)))
    (h : Subtree s (plug c (.fork (i + 1) (.fork i x y) z))) :
    Subtree s (plug c (.fork (i + 1) (.fork i x z) y)) := by
  revert ht h
  induction c with
  | hole => intro ht h; exact nni_preserves_lower_subtree small h
  | left r c v ih =>
      intro ht h
      have hin : i + 1 ∈ ranks (plug c (.fork (i + 1) (.fork i x y) z)) :=
        ranks_subset_plug c _ (by simp [ranks])
      cases h with
      | here =>
          have hl := ht.2.2.2 (i + 1) (Finset.mem_union_left _ hin)
          change r < i at small
          omega
      | left hs => exact Subtree.left (ih ht.2.1 hs)
      | right hs => exact Subtree.right hs
  | right r v c ih =>
      intro ht h
      have hin : i + 1 ∈ ranks (plug c (.fork (i + 1) (.fork i x y) z)) :=
        ranks_subset_plug c _ (by simp [ranks])
      cases h with
      | here =>
          have hl := ht.2.2.2 (i + 1) (Finset.mem_union_right _ hin)
          change r < i at small
          omega
      | left hs => exact Subtree.left hs
      | right hs => exact Subtree.right (ih ht.2.2.1 hs)

theorem lca_rank_mem {α : Type*} [DecidableEq α] (a b : α)
    (t : Shape α) {r : ℕ} (h : lca a b t = some r) : r ∈ ranks t := by
  revert h
  induction t with
  | leaf z => intro h; simp [lca] at h
  | fork q x y ihx ihy =>
      intro h
      simp only [lca] at h
      split_ifs at h with hx hy
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ihx h))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ihy h))
      · have heq : q = r := Option.some.inj h
        subst r
        simp [ranks]

theorem ranked_rank_bound {α : Type*} {N : ℕ} (t : Shape α)
    (ht : Ranked N t) {r : ℕ} (h : r ∈ ranks t) : r < N := by
  cases t with
  | leaf a => simp [ranks] at h
  | fork q x y =>
      simp only [ranks, Finset.mem_insert] at h
      rcases h with rfl | h
      · exact ht.1
      · exact lt_trans (ht.2.2.2 r h) ht.1

theorem ranked_fork_swap {α : Type*} (N r : ℕ) (x y : Shape α) :
    Ranked N (.fork r x y) ↔ Ranked N (.fork r y x) := by
  constructor
  · intro h
    refine ⟨h.1, h.2.2.1, h.2.1, ?_⟩
    intro q hq
    exact h.2.2.2 q (by simpa only [Finset.union_comm] using hq)
  · intro h
    refine ⟨h.1, h.2.2.1, h.2.1, ?_⟩
    intro q hq
    exact h.2.2.2 q (by simpa only [Finset.union_comm] using hq)

theorem ranked_forkWith_iff {α : Type*} (forward : Bool) (N r : ℕ)
    (x y : Shape α) :
    Ranked N (forkWith forward r x y) ↔ Ranked N (.fork r x y) := by
  cases forward with
  | false => exact ranked_fork_swap N r y x
  | true => rfl

theorem nni_oriented_ranked {α : Type*} {N i : ℕ} (outer inner : Bool)
    {x y z : Shape α}
    (h : Ranked N (forkWith outer (i + 1) (forkWith inner i x y) z))
    (notin : i ∉ ranks z) :
    Ranked N (forkWith outer (i + 1) (forkWith inner i x z) y) := by
  have hn : Ranked N (.fork (i + 1) (.fork i x y) z) := by
    simpa only [ranked_forkWith_iff, Ranked, ranks_forkWith, ranks] using h
  have hnew := nni_ranked hn notin
  simpa only [ranked_forkWith_iff, Ranked, ranks_forkWith, ranks] using hnew

theorem nni_oriented_bags {α : Type*} (i : ℕ) (outer inner : Bool)
    (x y z : Shape α) :
    rankBag (forkWith outer (i + 1) (forkWith inner i x y) z) =
      rankBag (forkWith outer (i + 1) (forkWith inner i x z) y) ∧
    leafBag (forkWith outer (i + 1) (forkWith inner i x y) z) =
      leafBag (forkWith outer (i + 1) (forkWith inner i x z) y) := by
  constructor <;>
    simp [rankBag_forkWith, leafBag_forkWith, add_assoc, add_comm, add_left_comm]

theorem nni_oriented_ranks {α : Type*} (i : ℕ) (outer inner : Bool)
    (x y z : Shape α) :
    ranks (forkWith outer (i + 1) (forkWith inner i x y) z) =
      ranks (forkWith outer (i + 1) (forkWith inner i x z) y) := by
  ext q
  simp only [ranks_forkWith, Finset.mem_insert, Finset.mem_union]
  tauto

/-- Complete validity for every raw child-order pattern of a contextual NNI. -/
theorem nni_oriented_context_dct_valid {α : Type*} {N i : ℕ} {u : Profile}
    (outer inner : Bool) (c : Context α) (x y z : Shape α)
    (h : DCTValid N u
      (plug c (forkWith outer (i + 1) (forkWith inner i x y) z))) :
    DCTValid N u
      (plug c (forkWith outer (i + 1) (forkWith inner i x z) y)) := by
  have hlocal := ranked_plug_inner c _ h.1
  have hunique := unique_plug_inner c _ h.2.1
  have hnormal : Unique (.fork (i + 1) (.fork i x y) z) := by
    simpa only [Unique, rankBag_forkWith, leafBag_forkWith, rankBag, leafBag] using hunique
  have hr := nni_oriented_ranks i outer inner x y z
  have hnew := nni_oriented_ranked outer inner hlocal (nni_rank_absent hnormal)
  rcases nni_oriented_bags i outer inner x y z with ⟨hrb, hlb⟩
  rcases bags_plug_congr c hrb hlb with ⟨hrc, hlc⟩
  refine ⟨ranked_plug_replace c hnew hr h.1, ?_, ?_, h.2.2.2⟩
  · change (rankBag (plug c _)).Nodup ∧ (leafBag (plug c _)).Nodup
    rw [← hrc, ← hlc]
    exact h.2.1
  · rw [← ranks_plug_congr c hr]
    exact h.2.2.1

theorem lower_subtree_fork_iff {α : Type*} {i r : ℕ}
    {s x y : Shape α} (small : RootBelow i s) (hr : i ≤ r) :
    Subtree s (.fork r x y) ↔ Subtree s x ∨ Subtree s y := by
  constructor
  · intro h
    cases h with
    | here => change r < i at small; omega
    | left hs => exact Or.inl hs
    | right hs => exact Or.inr hs
  · rintro (h | h)
    · exact Subtree.left h
    · exact Subtree.right h

theorem lower_subtree_forkWith_iff {α : Type*} {i r : ℕ}
    (forward : Bool) {s x y : Shape α} (small : RootBelow i s) (hr : i ≤ r) :
    Subtree s (forkWith forward r x y) ↔ Subtree s x ∨ Subtree s y := by
  cases forward with
  | false =>
      change Subtree s (.fork r y x) ↔ Subtree s x ∨ Subtree s y
      rw [lower_subtree_fork_iff small hr]
      exact or_comm
  | true => exact lower_subtree_fork_iff small hr

theorem nni_oriented_preserves_lower_subtree {α : Type*} {i : ℕ}
    (outer inner : Bool) {s x y z : Shape α} (small : RootBelow i s)
    (h : Subtree s (forkWith outer (i + 1) (forkWith inner i x y) z)) :
    Subtree s (forkWith outer (i + 1) (forkWith inner i x z) y) := by
  rw [lower_subtree_forkWith_iff outer small (by omega),
    lower_subtree_forkWith_iff inner small (le_refl i)] at h
  rw [lower_subtree_forkWith_iff outer small (by omega),
    lower_subtree_forkWith_iff inner small (le_refl i)]
  tauto

theorem nni_oriented_context_preserves_lower_subtree {α : Type*} {N i : ℕ}
    (outer inner : Bool) (c : Context α) {s x y z : Shape α}
    (small : RootBelow i s)
    (ht : Ranked N (plug c (forkWith outer (i + 1) (forkWith inner i x y) z)))
    (h : Subtree s (plug c (forkWith outer (i + 1) (forkWith inner i x y) z))) :
    Subtree s (plug c (forkWith outer (i + 1) (forkWith inner i x z) y)) := by
  revert ht h
  induction c with
  | hole => intro ht h; exact nni_oriented_preserves_lower_subtree outer inner small h
  | left r c v ih =>
      intro ht h
      have hin : i + 1 ∈ ranks (plug c
          (forkWith outer (i + 1) (forkWith inner i x y) z)) :=
        ranks_subset_plug c _ (by simp [ranks_forkWith])
      cases h with
      | here =>
          have hl := ht.2.2.2 (i + 1) (Finset.mem_union_left _ hin)
          change r < i at small
          omega
      | left hs => exact Subtree.left (ih ht.2.1 hs)
      | right hs => exact Subtree.right hs
  | right r v c ih =>
      intro ht h
      have hin : i + 1 ∈ ranks (plug c
          (forkWith outer (i + 1) (forkWith inner i x y) z)) :=
        ranks_subset_plug c _ (by simp [ranks_forkWith])
      cases h with
      | here =>
          have hl := ht.2.2.2 (i + 1) (Finset.mem_union_right _ hin)
          change r < i at small
          omega
      | left hs => exact Subtree.left hs
      | right hs => exact Subtree.right (ih ht.2.2.1 hs)

/-- Every certified raw crossing preserves actual DCT validity. In particular,
no valid-output premise is built into Crossing or used by this proof. The
source's preceding gap jump supplies the consecutive-time condition. -/
theorem crossing_preserves_dct_valid {α : Type*} [DecidableEq α]
    {N : ℕ} {u : Profile} {a b : α} {s t : Shape α} {j k : ℕ}
    (cross : Crossing a b s j t k) (valid : DCTValid N u s) :
    DCTValid N u t := by
  cases cross with
  | rank _ _ hat noedge =>
      have hi : k + 1 < N := ranked_rank_bound s valid.1 (lca_rank_mem a b s hat)
      exact rank_swap_dct_valid valid hi noedge
  | nni _ c x y z ha hb hxz hyz hao hbo =>
      exact nni_context_dct_valid c x y z valid
  | oriented _ outer inner c x y z pair hxz hyz hao hbo =>
      exact nni_oriented_context_dct_valid outer inner c x y z valid

end CompressedDCT
