import Mathlib

/-! Free child swaps and unit-cost rooted nearest-neighbour interchanges. -/

noncomputable section

namespace GeodesicNNIGap

inductive Tree where
  | leaf : ℕ → Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq

open GeodesicNNIGap.Tree

def taxa : Tree → Finset ℕ
  | leaf a => {a}
  | fork a b => taxa a ∪ taxa b

def clusters : Tree → Finset (Finset ℕ)
  | leaf _ => ∅
  | fork a b => insert (taxa a ∪ taxa b) (clusters a ∪ clusters b)

/-- Costed derivations in the ordinary rooted-NNI graph, with free child order. -/
inductive Moves : ℕ → Tree → Tree → Prop
  | refl (a) : Moves 0 a a
  | swap (a b) : Moves 0 (fork a b) (fork b a)
  | associate (a b c) : Moves 1 (fork (fork a b) c) (fork a (fork b c))
  | exchange (a b c) : Moves 1 (fork (fork a b) c) (fork (fork a c) b)
  | rightPivot (a b c) : Moves 1 (fork a (fork b c)) (fork (fork a c) b)
  | symm {k a b} : Moves k a b → Moves k b a
  | left {k a b} (c) : Moves k a b → Moves k (fork a c) (fork b c)
  | right {k a b} (c) : Moves k a b → Moves k (fork c a) (fork c b)
  | trans {k l a b c} : Moves k a b → Moves l b c → Moves (k+l) a c

def comb (a : Tree) : List Tree → Tree
  | [] => a
  | b :: bs => comb (fork a b) bs

theorem comb_append (a : Tree) (xs ys : List Tree) :
    comb a (xs ++ ys) = comb (comb a xs) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih (fork a x)

theorem Moves.comb {k : ℕ} {a b : Tree} (h : Moves k a b) (xs : List Tree) :
    Moves k (comb a xs) (comb b xs) := by
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih => exact ih (h.left x)

/-- Any adjacent swap of attached subtrees is one actual rooted NNI. -/
theorem adjacent_comb_swap (a b c : Tree) (xs ys : List Tree) :
    Moves 1 (comb a (xs ++ b :: c :: ys))
      (comb a (xs ++ c :: b :: ys)) := by
  rw [comb_append, comb_append]
  exact (Moves.exchange (comb a xs) b c).comb ys

/-- The unrestricted shortcut works also for arbitrary substituted subtrees. -/
theorem reverse_comb_shortcut (a x z : Tree) (xs : List Tree) :
    Moves (2 * xs.length + 1)
      (comb (fork a x) (xs ++ [z]))
      (comb (fork a z) (xs.reverse ++ [x])) := by
  induction xs generalizing x with
  | nil => simpa [comb] using Moves.exchange a x z
  | cons y ys ih =>
      have h₁ := (Moves.associate a x y).comb (ys ++ [z])
      have h₂ := ih (fork x y)
      have h₃ := Moves.rightPivot (comb (fork a z) ys.reverse) x y
      simp only [comb_append] at h₁ h₂
      have h := (h₁.trans h₂).trans h₃
      simp only [List.length_cons]
      convert h using 1 <;> simp [comb, comb_append, List.reverse_cons, Nat.mul_add,
        Nat.add_comm]
      omega

theorem Moves.taxa_eq {k : ℕ} {a b : Tree} (h : Moves k a b) : taxa a = taxa b := by
  induction h with
  | refl => rfl
  | swap => simp [taxa, Finset.union_comm]
  | associate => simp [taxa, Finset.union_assoc]
  | exchange => simp [taxa, Finset.union_comm, Finset.union_left_comm]
  | rightPivot => simp [taxa, Finset.union_comm, Finset.union_left_comm]
  | symm h ih => exact ih.symm
  | left c h ih => simp [taxa, ih]
  | right c h ih => simp [taxa, ih]
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem sdiff_triangle {α : Type*} [DecidableEq α] (s t u : Finset α) :
    (s \ u).card ≤ (s \ t).card + (t \ u).card := by
  have hsub : s \ u ⊆ (s \ t) ∪ (t \ u) := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
    by_cases hxt : x ∈ t
    · exact Or.inr ⟨hxt, hx.2⟩
    · exact Or.inl ⟨hx.1, hxt⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private theorem insert_union_sdiff_le {α : Type*} [DecidableEq α]
    (s t c : Finset α) (x : α) :
    (insert x (s ∪ c) \ insert x (t ∪ c)).card ≤ (s \ t).card := by
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union, not_or] at ha ⊢
  rcases ha.1 with hax | has | hac
  · exact (ha.2.1 hax).elim
  · exact ⟨has, ha.2.2.1⟩
  · exact (ha.2.2.2 hac).elim

private theorem local_difference_le_one (a b c : Tree) :
    (clusters (fork (fork a b) c) \ clusters (fork a (fork b c))).card ≤ 1 ∧
    (clusters (fork a (fork b c)) \ clusters (fork (fork a b) c)).card ≤ 1 := by
  constructor
  · have hs : clusters (fork (fork a b) c) \ clusters (fork a (fork b c)) ⊆
        {taxa a ∪ taxa b} := by
      intro x hx
      simp only [clusters, taxa, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_union, Finset.mem_singleton] at hx ⊢
      simp only [Finset.union_assoc] at hx
      tauto
    simpa using Finset.card_le_card hs
  · have hs : clusters (fork a (fork b c)) \ clusters (fork (fork a b) c) ⊆
        {taxa b ∪ taxa c} := by
      intro x hx
      simp only [clusters, taxa, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_union, Finset.mem_singleton] at hx ⊢
      simp only [Finset.union_assoc] at hx
      tauto
    simpa using Finset.card_le_card hs

/-- Every derivation changes at most one cluster per paid move, in either direction. -/
theorem Moves.cluster_difference_bound {k : ℕ} {a b : Tree} (h : Moves k a b) :
    (clusters a \ clusters b).card ≤ k ∧ (clusters b \ clusters a).card ≤ k := by
  induction h with
  | refl => simp
  | swap a b => simp [clusters, Finset.union_comm]
  | associate a b c => exact local_difference_le_one a b c
  | exchange a b c =>
      constructor <;> apply Finset.card_le_one.mpr <;> intro s hs t ht
      all_goals
        simp only [clusters, taxa, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_union] at hs ht
        simp only [Finset.union_comm, Finset.union_left_comm] at hs ht
        aesop
  | rightPivot a b c =>
      constructor <;> apply Finset.card_le_one.mpr <;> intro s hs t ht
      all_goals
        simp only [clusters, taxa, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_union] at hs ht
        simp only [Finset.union_comm, Finset.union_left_comm] at hs ht
        aesop
  | symm h ih => exact ⟨ih.2, ih.1⟩
  | @left k a b c h ih =>
      have ht := h.taxa_eq
      constructor
      · simpa [clusters, ht] using
          (insert_union_sdiff_le (clusters a) (clusters b) (clusters c) (taxa b ∪ taxa c)).trans ih.1
      · simpa [clusters, ht] using
          (insert_union_sdiff_le (clusters b) (clusters a) (clusters c) (taxa b ∪ taxa c)).trans ih.2
  | @right k a b c h ih =>
      have ht := h.taxa_eq
      constructor
      · simpa [clusters, ht, Finset.union_comm] using
          (insert_union_sdiff_le (clusters a) (clusters b) (clusters c) (taxa c ∪ taxa b)).trans ih.1
      · simpa [clusters, ht, Finset.union_comm] using
          (insert_union_sdiff_le (clusters b) (clusters a) (clusters c) (taxa c ∪ taxa b)).trans ih.2
  | trans h₁ h₂ ih₁ ih₂ =>
      constructor
      · exact (sdiff_triangle _ _ _).trans (Nat.add_le_add ih₁.1 ih₂.1)
      · exact (sdiff_triangle _ _ _).trans (by simpa [Nat.add_comm] using Nat.add_le_add ih₂.2 ih₁.2)


def leafBag : Tree → Multiset ℕ
  | leaf a => {a}
  | fork a b => leafBag a + leafBag b

theorem Moves.leafBag_eq {k : ℕ} {a b : Tree} (h : Moves k a b) :
    leafBag a = leafBag b := by
  induction h with
  | refl => rfl
  | swap => simp [leafBag, add_comm]
  | associate => simp [leafBag, add_assoc]
  | exchange => simp [leafBag, add_comm, add_left_comm]
  | rightPivot => simp [leafBag, add_comm, add_left_comm]
  | symm h ih => exact ih.symm
  | left c h ih => simp [leafBag, ih]
  | right c h ih => simp [leafBag, ih]
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Moves.preserves_distinct_taxa {k : ℕ} {a b : Tree} (h : Moves k a b)
    (ha : (leafBag a).Nodup) : (leafBag b).Nodup := by
  rwa [← h.leafBag_eq]

def forward : ℕ → Tree
  | 0 => leaf 0
  | n+1 => fork (forward n) (leaf (n+1))

def middle (k : ℕ) : List Tree := (List.range k).map (fun i => leaf (i+2))

def start (k : ℕ) : Tree :=
  comb (fork (leaf 0) (leaf 1)) (middle k ++ [leaf (k+2)])

def finish (k : ℕ) : Tree :=
  comb (fork (leaf 0) (leaf (k+2))) ((middle k).reverse ++ [leaf 1])

theorem start_eq_forward (k : ℕ) : start k = forward (k+2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hs : start (k+1) = fork (start k) (leaf (k+3)) := by
        simp [start, middle, List.range_succ, comb_append, comb, List.append_assoc]
      rw [hs, ih]
      rfl

theorem forward_taxa (m : ℕ) : taxa (forward m) = Finset.range (m+1) := by
  induction m with
  | zero => simp [forward, taxa]
  | succ m ih =>
      simp [forward, taxa, ih, Finset.range_add_one, Finset.insert_comm]

theorem forward_clusters (m : ℕ) : clusters (forward m) =
    (Finset.range m).image (fun i => Finset.range (i+2)) := by
  induction m with
  | zero => simp [forward, clusters]
  | succ m ih =>
      simp [forward, clusters, forward_taxa, taxa, ih, Finset.range_add_one, Finset.insert_comm]

theorem forward_cluster_card (m : ℕ) : (clusters (forward m)).card = m := by
  have hinj : Function.Injective (fun i : ℕ => Finset.range (i+2)) := by
    intro i j h
    have hc := congrArg Finset.card h
    simp only [Finset.card_range] at hc
    omega
  rw [forward_clusters, Finset.card_image_of_injective _ hinj, Finset.card_range]

theorem forward_last_only_at_root (m : ℕ) (C : Finset ℕ)
    (hC : C ∈ clusters (forward m)) (hm : m ∈ C) :
    C = Finset.range (m+1) := by
  rw [forward_clusters] at hC
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC
  simp only [Finset.mem_range] at hi hm
  have he : i+2 = m+1 := by omega
  rw [he]

theorem comb_clusters_contain (a : Tree) (xs : List Tree) (v : ℕ)
    (ha : v ∈ taxa a) (hca : ∀ C ∈ clusters a, v ∈ C)
    (hx : ∀ b ∈ xs, clusters b = ∅) :
    ∀ C ∈ clusters (comb a xs), v ∈ C := by
  induction xs generalizing a with
  | nil => exact hca
  | cons b bs ih =>
      apply ih (fork a b)
      · exact Finset.mem_union_left _ ha
      · intro C hC
        have hb : clusters b = ∅ := hx b (by simp)
        simp only [clusters, hb, Finset.union_empty, Finset.mem_insert] at hC
        rcases hC with rfl | hC
        · exact Finset.mem_union_left _ ha
        · exact hca C hC
      · intro t ht
        exact hx t (by simp [ht])

theorem finish_clusters_contain_last (k : ℕ) :
    ∀ C ∈ clusters (finish k), k+2 ∈ C := by
  apply comb_clusters_contain
  · simp [taxa]
  · intro C hC
    simp only [clusters, taxa, Finset.union_empty, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hC
    subst C
    simp
  · intro b hb
    simp only [List.mem_append, List.mem_reverse, List.mem_map,
      List.mem_singleton, middle] at hb
    rcases hb with ⟨i, hi, rfl⟩ | rfl <;> rfl

theorem reversal_shortcut (k : ℕ) : Moves (2*k+1) (start k) (finish k) := by
  simpa [start, finish, middle] using
    reverse_comb_shortcut (leaf 0) (leaf 1) (leaf (k+2)) (middle k)

/-- The clade lower bound applies to every ordinary-NNI derivation. -/
theorem reversal_path_lower_bound (k r : ℕ) (h : Moves r (start k) (finish k)) :
    k+1 ≤ r := by
  let root := Finset.range (k+3)
  have hcard : (clusters (start k)).card = k+2 := by
    rw [start_eq_forward, forward_cluster_card]
  have hroot : root ∈ clusters (start k) := by
    rw [start_eq_forward, forward_clusters]
    exact Finset.mem_image.mpr ⟨k+1, by simp, rfl⟩
  have hsub : (clusters (start k)).erase root ⊆ clusters (start k) \ clusters (finish k) := by
    intro C hC
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hC
    refine Finset.mem_sdiff.mpr ⟨hmem, ?_⟩
    intro hfin
    have hlast := finish_clusters_contain_last k C hfin
    have hr := forward_last_only_at_root (k+2) C
      (by simpa [start_eq_forward] using hmem) hlast
    exact hne hr
  have he : ((clusters (start k)).erase root).card = k+1 := by
    rw [Finset.card_erase_of_mem hroot, hcard]
    omega
  have hlo := Finset.card_le_card hsub
  rw [he] at hlo
  exact hlo.trans h.cluster_difference_bound.1

open scoped Classical in
noncomputable def reversalDistance (k : ℕ) : ℕ :=
  Nat.find (show ∃ r, Moves r (start k) (finish k) from ⟨_, reversal_shortcut k⟩)

theorem reversal_distance_bounds (k : ℕ) :
    k+1 ≤ reversalDistance k ∧ reversalDistance k ≤ 2*k+1 := by
  constructor
  · classical
    have hh : ∃ r, Moves r (start k) (finish k) := ⟨_, reversal_shortcut k⟩
    exact reversal_path_lower_bound k _ (Nat.find_spec hh)
  · classical
    have hh : ∃ r, Moves r (start k) (finish k) := ⟨_, reversal_shortcut k⟩
    exact Nat.find_min' hh (reversal_shortcut k)

def indicator3 (x y z : ℕ) (s : Multiset ℕ) : ℕ :=
  if x ∈ s ∧ y ∈ s ∧ z ∉ s then 1 else 0

def depth3 (x y z : ℕ) : Tree → ℕ
  | leaf _ => 0
  | fork a b => depth3 x y z a + depth3 x y z b +
    indicator3 x y z (leafBag a + leafBag b)

theorem indicator3_le (x y z : ℕ) (s : Multiset ℕ) : indicator3 x y z s ≤ 1 := by
  unfold indicator3
  split <;> omega

theorem Moves.depth3_bound {r : ℕ} {u v : Tree} (h : Moves r u v) (x y z : ℕ) :
    depth3 x y z u ≤ depth3 x y z v + r ∧ depth3 x y z v ≤ depth3 x y z u + r := by
  induction h with
  | refl => simp
  | swap a b => simp [depth3, add_comm]
  | associate a b c | exchange a b c | rightPivot a b c =>
    have hab := indicator3_le x y z (leafBag a + leafBag b)
    have hac := indicator3_le x y z (leafBag a + leafBag c)
    have hbc := indicator3_le x y z (leafBag b + leafBag c)
    simp only [depth3, leafBag, add_assoc, add_comm, add_left_comm] at hab hac hbc ⊢
    omega
  | symm _ ih => exact ih.symm
  | left c h ih | right c h ih =>
    simp only [depth3, h.leafBag_eq]
    omega
  | trans _ _ ih₁ ih₂ => omega

theorem Moves.split_at {r : ℕ} {a b : Tree} (h : Moves r a b) (i : ℕ) (hi : i ≤ r) :
    ∃ c, Moves i a c ∧ Moves (r-i) c b := by
  induction h generalizing i with
  | refl a =>
    obtain rfl : i = 0 := by omega
    exact ⟨_, .refl _, .refl _⟩
  | swap a b =>
    obtain rfl : i = 0 := by omega
    exact ⟨_, .refl _, .swap a b⟩
  | associate a b c =>
    interval_cases i
    · exact ⟨_, .refl _, .associate a b c⟩
    · exact ⟨_, .associate a b c, .refl _⟩
  | exchange a b c =>
    interval_cases i
    · exact ⟨_, .refl _, .exchange a b c⟩
    · exact ⟨_, .exchange a b c, .refl _⟩
  | rightPivot a b c =>
    interval_cases i
    · exact ⟨_, .refl _, .rightPivot a b c⟩
    · exact ⟨_, .rightPivot a b c, .refl _⟩
  | @symm k a b h ih =>
    obtain ⟨t,h₁,h₂⟩ := ih (k-i) (by omega)
    rw [show k-(k-i) = i by omega] at h₂
    exact ⟨t, h₂.symm,h₁.symm⟩
  | left c _ ih =>
    obtain ⟨t,h₁,h₂⟩ := ih i hi
    exact ⟨_, h₁.left c,h₂.left c⟩
  | right c _ ih =>
    obtain ⟨t,h₁,h₂⟩ := ih i hi
    exact ⟨_, h₁.right c,h₂.right c⟩
  | @trans k l a b c f g ih₁ ih₂ =>
    by_cases h : i ≤ k
    · obtain ⟨t,h₁,h₂⟩ := ih₁ i h
      rw [show k+l-i = k-i+l by omega]
      exact ⟨t,h₁,h₂.trans g⟩
    · obtain ⟨t,h₁,h₂⟩ := ih₂ (i-k) (by omega)
      have ht := f.trans h₁
      rw [show k+(i-k) = i by omega] at ht
      rw [show k+l-i = l-(i-k) by omega]
      exact ⟨t,ht,h₂⟩

theorem depth3_support {x y z : ℕ} {a : Tree} (h : 0 < depth3 x y z a) :
    x ∈ leafBag a ∧ y ∈ leafBag a := by
  induction a with
  | leaf i => simp [depth3] at h
  | fork a b ha hb =>
    rw [depth3] at h
    by_cases h₁ : 0 < depth3 x y z a
    · obtain ⟨hx,hy⟩ := ha h₁
      simp [leafBag,hx,hy]
    by_cases h₂ : 0 < depth3 x y z b
    · obtain ⟨hx,hy⟩ := hb h₂
      simp [leafBag,hx,hy]
    unfold indicator3 at h
    split at h
    · rename_i htest
      exact ⟨htest.1,htest.2.1⟩
    omega

theorem depth3_exclusive (x y z : ℕ) (a : Tree) (hx : (leafBag a).count x ≤ 1) :
    depth3 x y z a = 0 ∨ depth3 x z y a = 0 := by
  by_contra! h
  induction a with
  | leaf i => simp [depth3] at h
  | fork a b ha hb =>
    have hy := (depth3_support (Nat.pos_of_ne_zero h.1)).2
    have hz := (depth3_support (Nat.pos_of_ne_zero h.2)).2
    rw [leafBag,Multiset.count_add] at hx
    rw [leafBag] at hy hz
    simp only [depth3,indicator3,hy,hz,not_true_eq_false,and_false,ite_false,add_zero] at h
    by_cases hxa : x ∈ leafBag a
    · have hxb : x ∉ leafBag b := by
        intro ht
        have hp := Multiset.count_pos.mpr hxa
        have hq := Multiset.count_pos.mpr ht
        omega
      have d (u v : ℕ) : depth3 x u v b = 0 :=
        by_contra fun he => hxb (depth3_support (Nat.pos_of_ne_zero he)).1
      apply ha (by omega)
      simpa only [d,add_zero] using h
    · have d (u v : ℕ) : depth3 x u v a = 0 :=
        by_contra fun he => hxa (depth3_support (Nat.pos_of_ne_zero he)).1
      apply hb (by omega)
      simpa only [d,zero_add] using h

theorem triplet_bound {r x y z : ℕ} {a b : Tree} (h : Moves r a b)
    (hx : (leafBag a).count x ≤ 1) (ha : 0 < depth3 x y z a)
    (hb : 0 < depth3 x z y b) :
    depth3 x y z a + depth3 x z y b ≤ r + 1 := by
  have hzero := (depth3_exclusive x y z b (by rwa [← h.leafBag_eq])).resolve_right hb.ne'
  have hbnd := (h.depth3_bound x y z).1
  obtain ⟨c,h₁,h₂⟩ := h.split_at (depth3 x y z a - 1) (by omega)
  have hpos := (h₁.depth3_bound x y z).1
  have hsep := depth3_exclusive x y z c (by rwa [← h₁.leafBag_eq])
  have hlow := (h₂.depth3_bound x z y).2
  omega

theorem comb_depth3 (x y z : ℕ) (a : Tree) (xs : List Tree)
    (hx : x ∈ leafBag a) (hy : y ∈ leafBag a) (hz : z ∉ leafBag a)
    (hxs : ∀ t ∈ xs, ∃ i, t = leaf i ∧ i ≠ x ∧ i ≠ z) :
    depth3 x y z (comb a xs) = depth3 x y z a + xs.length ∧
    (leafBag (comb a xs)).count x = (leafBag a).count x := by
  induction xs generalizing a with
  | nil => simp [comb]
  | cons t ts ih =>
    obtain ⟨i, rfl,hi,hiz⟩ := hxs t (by simp)
    have hh := ih (fork a (leaf i)) (by simp [leafBag,hx]) (by simp [leafBag,hy])
      (by simp [leafBag,hz,hiz.symm]) (fun t ht => hxs t (by simp [ht]))
    simp only [comb,List.length_cons]
    rw [hh.1,hh.2]
    simp [leafBag,depth3,indicator3,hz,hx,hy,hiz.symm,hi.symm,add_comm,
      add_left_comm]

theorem reversal_depths (k : ℕ) :
    depth3 0 1 (k+2) (start k) = k+1 ∧
    depth3 0 (k+2) 1 (finish k) = k+1 ∧ (leafBag (start k)).count 0 = 1 := by
  have f := comb_depth3 0 1 (k+2) (fork (leaf 0) (leaf 1)) (middle k)
    (by simp [leafBag]) (by simp [leafBag]) (by simp [leafBag]) (by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
      exact ⟨i+2,rfl,by omega,by simp at hi; omega⟩)
  have g := comb_depth3 0 (k+2) 1 (fork (leaf 0) (leaf (k+2))) (middle k).reverse
    (by simp [leafBag]) (by simp [leafBag]) (by simp [leafBag]) (by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht)
      exact ⟨i+2,rfl,by omega,by omega⟩)
  have len : (middle k).length = k := by simp [middle]
  simp only [start,finish,comb_append,comb,depth3,leafBag]
  rw [f.1,g.1,Multiset.count_add,f.2]
  simp [depth3,indicator3,leafBag,len,add_comm]

theorem reversal_exact (k : ℕ) : reversalDistance k = 2*k+1 := by
  classical
  have hh : ∃ r, Moves r (start k) (finish k) := ⟨_, reversal_shortcut k⟩
  obtain ⟨ha,hb,hx⟩ := reversal_depths k
  have h := triplet_bound (x := 0) (y := 1) (z := k+2) (Nat.find_spec hh)
    hx.le (by omega) (by omega)
  change depth3 0 1 (k+2) (start k) + depth3 0 (k+2) 1 (finish k) ≤ reversalDistance k + 1 at h
  have hu := (reversal_distance_bounds k).2
  omega

theorem reversal_excess (k : ℕ) :
    (k+2).choose 2 = reversalDistance k + k.choose 2 := by
  rw [reversal_exact, Nat.choose_succ_succ, Nat.choose_succ_succ k 1,
    Nat.choose_one_right, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]
  omega

end GeodesicNNIGap
