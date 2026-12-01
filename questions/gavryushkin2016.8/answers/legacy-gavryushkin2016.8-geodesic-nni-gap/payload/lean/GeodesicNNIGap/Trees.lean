import Mathlib

/-!
Literal binary trees and a transparent rooted-NNI path presentation.
Child-order exchanges cost zero; each of the three local reassociations costs
one genuine rooted NNI. Context constructors preserve that cost. No distance
or shortcut conclusion is an axiom or an input hypothesis.
-/

noncomputable section

namespace GeodesicNNIGap

inductive Tree where
  | leaf : ℕ → Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq

open Tree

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
      have h := (h₁.trans h₂).trans h₃
      simpa [comb, comb_append, List.reverse_cons, Nat.mul_add,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem Moves.taxa_eq {k : ℕ} {a b : Tree} (h : Moves k a b) : taxa a = taxa b := by
  induction h with
  | refl => rfl
  | swap => simp [taxa, Finset.union_comm]
  | associate => simp [taxa, Finset.union_assoc]
  | exchange => simp [taxa, Finset.union_assoc, Finset.union_comm, Finset.union_left_comm]
  | rightPivot => simp [taxa, Finset.union_assoc, Finset.union_comm, Finset.union_left_comm]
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
  | swap a b => simp [clusters, taxa, Finset.union_comm]
  | associate a b c => exact local_difference_le_one a b c
  | exchange a b c =>
      constructor <;> apply Finset.card_le_one.mpr <;> intro s hs t ht
      all_goals
        simp only [clusters, taxa, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_union] at hs ht
        simp only [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm] at hs ht
        aesop
  | rightPivot a b c =>
      constructor <;> apply Finset.card_le_one.mpr <;> intro s hs t ht
      all_goals
        simp only [clusters, taxa, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_union] at hs ht
        simp only [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm] at hs ht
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
  | exchange => simp [leafBag, add_assoc, add_comm, add_left_comm]
  | rightPivot => simp [leafBag, add_assoc, add_comm, add_left_comm]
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
      simp [forward, taxa, ih, Finset.range_succ, Finset.union_assoc,
        Finset.union_comm, Finset.union_left_comm]

theorem forward_clusters (m : ℕ) : clusters (forward m) =
    (Finset.range m).image (fun i => Finset.range (i+2)) := by
  induction m with
  | zero => simp [forward, clusters]
  | succ m ih =>
      simp [forward, clusters, forward_taxa, ih, Finset.range_succ,
        Finset.union_comm, Finset.union_assoc, Finset.union_left_comm]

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

noncomputable def reversalDistance (k : ℕ) : ℕ :=
  Nat.find (show ∃ r, Moves r (start k) (finish k) from ⟨_, reversal_shortcut k⟩)

theorem reversal_distance_bounds (k : ℕ) :
    k+1 ≤ reversalDistance k ∧ reversalDistance k ≤ 2*k+1 := by
  constructor
  · exact reversal_path_lower_bound k _ (Nat.find_spec _)
  · exact Nat.find_min' _ (reversal_shortcut k)

end GeodesicNNIGap
