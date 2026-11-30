module

public import OneComponentNormal.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.Permutation

@[expose] public section

namespace OneComponentNormal.Core

open scoped BigOperators

/-- A chain of reticulation parents above one ordinary leaf. -/
def chain : List ℕ → ℕ → Core
  | [], a => leaf a
  | r :: rs, a => mark r (chain rs a)

@[simp] theorem leaves_chain (rs : List ℕ) (a : ℕ) :
    (chain rs a).leaves = {a} := by
  induction rs <;> simp [chain, *]

@[simp] theorem marks_chain (rs : List ℕ) (a : ℕ) :
    (chain rs a).marks = (rs : Multiset ℕ) := by
  induction rs <;> simp [chain, *]

@[simp] theorem minLeaf_chain (rs : List ℕ) (a : ℕ) :
    (chain rs a).minLeaf = a := by
  induction rs <;> simp [chain, minLeaf, *]

@[simp] theorem canonical_chain (rs : List ℕ) (a : ℕ) :
    (chain rs a).Canonical := by
  induction rs <;> simp [chain, Canonical, *]

@[simp] theorem normal_chain_iff (rs : List ℕ) (a : ℕ) :
    (chain rs a).Normal ↔ rs.Nodup := by
  induction rs <;> simp [chain, Normal, *]

/-- A core with one ordinary leaf has no binary branch. -/
theorem exists_chain_of_one_leaf {t : Core} (h : t.leaves.card = 1) :
    ∃ rs a, t = chain rs a := by
  induction t with
  | leaf a => exact ⟨[], a, rfl⟩
  | mark r t ih =>
    obtain ⟨rs, a, rfl⟩ := ih h
    exact ⟨r :: rs, a, rfl⟩
  | fork t u iht ihu =>
    have ht : 0 < t.leaves.card := Multiset.card_pos.mpr (leaves_nonempty t)
    have hu : 0 < u.leaves.card := Multiset.card_pos.mpr (leaves_nonempty u)
    simp only [leaves_fork, Multiset.card_add] at h
    omega

/-- A completed normal core cannot start with a reticulation parent. -/
theorem not_matches_mark_complete (U D : Finset ℕ) (r : ℕ) (t : Core) :
    ¬ Matches U ∅ D (mark r t) := by
  intro h
  have hn : r ∉ t.marks := h.2.2.1.1
  have hc := congrArg (Multiset.count r) h.2.1
  simp only [marks_mark, Multiset.count_add, Multiset.count_singleton_self,
    Finset.empty_val, Multiset.count_zero, zero_add, Multiset.count_eq_zero.mpr hn] at hc
  omega

/-- Two repetition-free lists jointly containing each label twice each contain
exactly the whole label set. -/
theorem two_nodup_summands {l r : List ℕ} (D : Finset ℕ)
    (hl : l.Nodup) (hr : r.Nodup)
    (h : (l : Multiset ℕ) + (r : Multiset ℕ) = D.val + D.val) :
    (l : Multiset ℕ) = D.val ∧ (r : Multiset ℕ) = D.val := by
  have hc (x : ℕ) := congrArg (Multiset.count x) h
  have hl' (x : ℕ) : Multiset.count x (l : Multiset ℕ) ≤ 1 :=
    Multiset.nodup_iff_count_le_one.mp (show (l : Multiset ℕ).Nodup from by simpa using hl) x
  have hr' (x : ℕ) : Multiset.count x (r : Multiset ℕ) ≤ 1 :=
    Multiset.nodup_iff_count_le_one.mp (show (r : Multiset ℕ).Nodup from by simpa using hr) x
  constructor <;> apply Multiset.ext.mpr <;> intro x
  · have hcx := hc x
    simp only [Multiset.count_add] at hcx
    have := hl' x
    have := hr' x
    omega
  · have hcx := hc x
    simp only [Multiset.count_add] at hcx
    have := hl' x
    have := hr' x
    omega

/-- Complete classification at two ordinary leaves, for every reticulation set.
The two sides are arbitrary independent permutations of that set. -/
theorem matches_two_leaves_iff (a b : ℕ) (hab : a < b) (D : Finset ℕ) (t : Core) :
    Matches {a, b} ∅ D t ↔
      ∃ l r : List ℕ, (l : Multiset ℕ) = D.val ∧ (r : Multiset ℕ) = D.val ∧
        t = fork (chain l a) (chain r b) := by
  constructor
  · intro h
    cases t with
    | leaf x =>
      have hc := congrArg Multiset.card h.1
      simp [hab.ne] at hc
    | mark x t => exact False.elim (not_matches_mark_complete _ _ _ _ h)
    | fork t u =>
      have ht : 0 < t.leaves.card := Multiset.card_pos.mpr (leaves_nonempty t)
      have hu : 0 < u.leaves.card := Multiset.card_pos.mpr (leaves_nonempty u)
      have hc := congrArg Multiset.card h.1
      simp only [leaves_fork, Multiset.card_add, Finset.card_val] at hc
      have hpair : ({a,b} : Finset ℕ).card = 2 := by simp [hab.ne]
      rw [hpair] at hc
      obtain ⟨l, a', rfl⟩ := exists_chain_of_one_leaf (show t.leaves.card = 1 by omega)
      obtain ⟨r, b', rfl⟩ := exists_chain_of_one_leaf (show u.leaves.card = 1 by omega)
      have ha' : a' = a ∨ a' = b := by
        have hm : a' ∈ (fork (chain l a') (chain r b')).leaves := by simp
        rw [h.1] at hm
        simpa using hm
      have hb' : b' = a ∨ b' = b := by
        have hm : b' ∈ (fork (chain l a') (chain r b')).leaves := by simp
        rw [h.1] at hm
        simpa using hm
      have hab' : a' < b' := by simpa [Canonical] using h.2.2.2.1
      have ha : a' = a := by omega
      have hb : b' = b := by omega
      subst a'
      subst b'
      have hl : l.Nodup := (normal_chain_iff l a).mp h.2.2.1.1
      have hr : r.Nodup := (normal_chain_iff r b).mp h.2.2.1.2
      have hm : (l : Multiset ℕ) + (r : Multiset ℕ) = D.val + D.val := by
        simpa using h.2.1
      obtain ⟨hlD, hrD⟩ := two_nodup_summands D hl hr hm
      exact ⟨l, r, hlD, hrD, rfl⟩
  · rintro ⟨l, r, hl, hr, rfl⟩
    have hnl : l.Nodup := by
      change (l : Multiset ℕ).Nodup
      rw [hl]
      exact D.nodup
    have hnr : r.Nodup := by
      change (r : Multiset ℕ).Nodup
      rw [hr]
      exact D.nodup
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [leaves_fork, leaves_chain, leaves_chain,
        Finset.insert_val_of_notMem (by simpa using hab.ne), Finset.singleton_val]
      rfl
    · simp [hl, hr]
    · exact ⟨(normal_chain_iff l a).mpr hnl, (normal_chain_iff r b).mpr hnr⟩
    · exact ⟨by simpa using hab, canonical_chain _ _, canonical_chain _ _⟩

/-- Every completed nontrivial normal core needs at least two ordinary leaves. -/
theorem two_leaves_le_of_reticulation {U D : Finset ℕ} {t : Core}
    (hD : D.Nonempty) (h : Matches U ∅ D t) : 2 ≤ U.card := by
  have hp : 0 < t.leaves.card := Multiset.card_pos.mpr (leaves_nonempty t)
  rw [h.1, Finset.card_val] at hp
  by_contra hh
  have hU : t.leaves.card = 1 := by rw [h.1, Finset.card_val]; omega
  obtain ⟨rs, a, rfl⟩ := exists_chain_of_one_leaf hU
  have hn : rs.Nodup := (normal_chain_iff _ _).mp h.2.2.1
  obtain ⟨r, hr⟩ := hD
  have hc := congrArg (Multiset.count r) h.2.1
  have hcount : Multiset.count r (rs : Multiset ℕ) ≤ 1 :=
    Multiset.nodup_iff_count_le_one.mp (show (rs : Multiset ℕ).Nodup from by simpa using hn) r
  have hd : Multiset.count r D.val = 1 :=
    Multiset.count_eq_one_of_mem D.nodup hr
  simp only [marks_chain, Finset.empty_val, zero_add, Multiset.count_add, hd] at hc
  omega

/-- The finite set of permutations of a fixed label set. -/
def permutations (D : Finset ℕ) : Finset (List ℕ) :=
  (D.sort (· ≤ ·)).permutations.toFinset

@[simp] theorem mem_permutations_iff (D : Finset ℕ) (l : List ℕ) :
    l ∈ permutations D ↔ (l : Multiset ℕ) = D.val := by
  rw [permutations, List.mem_toFinset, List.mem_permutations,
    ← Multiset.coe_eq_coe, Finset.sort_eq]

@[simp] theorem card_permutations (D : Finset ℕ) :
    (permutations D).card = D.card.factorial := by
  rw [permutations, List.toFinset_card_of_nodup
    (List.nodup_permutations _ (D.sort_nodup _)), List.length_permutations,
    Finset.length_sort]

theorem chain_injective (a : ℕ) : Function.Injective (fun l : List ℕ => chain l a) := by
  intro l r
  induction l generalizing r with
  | nil => cases r <;> simp [chain]
  | cons x xs ih =>
    cases r with
    | nil => simp [chain]
    | cons y ys =>
      intro h
      have h' : x = y ∧ chain xs a = chain ys a := Core.mark.inj h
      exact congrArg₂ List.cons h'.1 (ih h'.2)

/-- The two chain orders are recovered uniquely from the core. -/
theorem two_chain_injective (a b : ℕ) : Function.Injective
    (fun p : List ℕ × List ℕ => fork (chain p.1 a) (chain p.2 b)) := by
  intro p q h
  have he := Core.fork.inj h
  exact Prod.ext (chain_injective a he.1) (chain_injective b he.2)

/-- The classification includes uniqueness of the complete permutation pair. -/
theorem matches_two_leaves_unique (a b : ℕ) (hab : a < b) (D : Finset ℕ) (t : Core) :
    Matches {a, b} ∅ D t ↔
      ∃! p : List ℕ × List ℕ, (p.1 : Multiset ℕ) = D.val ∧
        (p.2 : Multiset ℕ) = D.val ∧ t = fork (chain p.1 a) (chain p.2 b) := by
  constructor
  · intro h
    obtain ⟨l, r, hl, hr, ht⟩ := (matches_two_leaves_iff a b hab D t).mp h
    refine ⟨(l, r), ⟨hl, hr, ht⟩, ?_⟩
    intro q hq
    exact two_chain_injective a b (hq.2.2.symm.trans ht)
  · rintro ⟨p, hp, _⟩
    exact (matches_two_leaves_iff a b hab D t).mpr ⟨p.1, p.2, hp.1, hp.2.1, hp.2.2⟩

/-- Exact enumerated equality, not merely an upper bound. -/
theorem objects_two_leaves (a b : ℕ) (hab : a < b) (D : Finset ℕ) :
    objects {a,b} ∅ D = (permutations D ×ˢ permutations D).image
      (fun p => fork (chain p.1 a) (chain p.2 b)) := by
  ext t
  simp only [mem_objects_iff, matches_two_leaves_iff _ _ hab,
    Finset.mem_image, Finset.mem_product, mem_permutations_iff]
  constructor
  · rintro ⟨l, r, hl, hr, rfl⟩
    exact ⟨(l,r), ⟨hl,hr⟩, rfl⟩
  · rintro ⟨⟨l,r⟩, ⟨hl,hr⟩, rfl⟩
    exact ⟨l,r,hl,hr,rfl⟩

/-- The two independent permutations give the square of a factorial. -/
theorem count_two_leaves (U D : Finset ℕ) (hU : U.card = 2) :
    count U ∅ D = D.card.factorial ^ 2 := by
  have hpair (a b : ℕ) (hlt : a < b) : count {a,b} ∅ D = D.card.factorial ^ 2 := by
    rw [count, objects_two_leaves _ _ hlt]
    rw [Finset.card_image_of_injective _ (two_chain_injective a b), Finset.card_product,
      card_permutations, pow_two]
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hU
  by_cases hlt : a < b
  · exact hpair a b hlt
  · rw [Finset.pair_comm]
    exact hpair b a (by omega)

/-- Independent finite set count, forgetting any choice of an ordinary-leaf pair. -/
def extremalCount (X : Finset ℕ) : ℕ :=
  ((X.powersetCard 2).biUnion (fun U => objects U ∅ (X \ U))).card

/-- Different ordinary-leaf sets give disjoint sets of actual core terms. -/
theorem extremal_count_eq_sum (X : Finset ℕ) :
    extremalCount X = ∑ U ∈ X.powersetCard 2, count U ∅ (X \ U) := by
  have hd : (↑(X.powersetCard 2) : Set (Finset ℕ)).PairwiseDisjoint
      (fun U => objects U ∅ (X \ U)) := by
    intro U _ V _ hne
    apply Finset.disjoint_left.mpr
    intro t htU htV
    apply hne
    apply Finset.val_injective
    exact ((mem_objects_iff U ∅ (X \ U) t).mp htU).1.symm.trans
      ((mem_objects_iff V ∅ (X \ V) t).mp htV).1
  simpa [extremalCount, count] using Finset.card_biUnion hd

/-- Uniform formula for maximally reticulated one-component normal cores. -/
theorem extremal_count_formula (X : Finset ℕ) :
    extremalCount X = X.card.choose 2 * (X.card - 2).factorial ^ 2 := by
  rw [extremal_count_eq_sum]
  calc
    ∑ U ∈ X.powersetCard 2, count U ∅ (X \ U) =
        ∑ U ∈ X.powersetCard 2, (X.card - 2).factorial ^ 2 := by
      apply Finset.sum_congr rfl
      intro U hU
      obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hU
      rw [count_two_leaves _ _ hcard, Finset.card_sdiff_of_subset hsub, hcard]
    _ = X.card.choose 2 * (X.card - 2).factorial ^ 2 := by simp

end OneComponentNormal.Core
