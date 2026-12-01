module

public import AstralRatio.Comb

@[expose] public section

namespace AstralHierarchy

variable {α : Type*} [DecidableEq α]

def optLeaves : Option (Tree α) → Finset α
  | none => ∅
  | some t => leaves t

def optClusters (t : Option (Tree α)) : Finset (Finset α) :=
  t.elim ∅ clusters

/-- Join surviving children, suppressing a unary vertex. -/
def join : Option (Tree α) → Option (Tree α) → Option (Tree α)
  | none, r => r
  | l, none => l
  | some l, some r => some (.fork l r)

def restrict : Tree α → Finset α → Option (Tree α)
  | .leaf a, S => if a ∈ S then some (.leaf a) else none
  | .fork l r, S => join (restrict l S) (restrict r S)

theorem optLeaves_join (l r : Option (Tree α)) :
    optLeaves (join l r) = optLeaves l ∪ optLeaves r := by
  cases l <;> cases r <;> simp [join, optLeaves, leaves]

theorem mem_optClusters_join (l r : Option (Tree α)) (A : Finset α) :
    A ∈ optClusters (join l r) ↔
      A ∈ optClusters l ∨ A ∈ optClusters r ∨
        (A = optLeaves l ∪ optLeaves r ∧ A.Nonempty) := by
  cases l with
  | none =>
    cases r with
    | none => simp [join, optClusters, Option.elim, optLeaves]
    | some r =>
      simp only [join, optClusters, Option.elim, optLeaves, Finset.empty_union,
        Finset.notMem_empty, false_or]
      constructor
      · exact Or.inl
      · rintro (h | ⟨rfl, _⟩)
        · exact h
        · exact leaves_mem_clusters r
  | some l =>
    cases r with
    | none =>
      simp only [join, optClusters, Option.elim, optLeaves, Finset.union_empty,
        Finset.notMem_empty, false_or]
      constructor
      · exact Or.inl
      · rintro (h | ⟨rfl, _⟩)
        · exact h
        · exact leaves_mem_clusters l
    | some r =>
      simp only [join, optClusters, Option.elim, optLeaves, clusters,
        Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inr ⟨h, h.symm ▸ leaves_nonempty (.fork l r)⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rintro (h | h | ⟨h, _⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h

theorem leaves_restrict (t : Tree α) (S : Finset α) :
    optLeaves (restrict t S) = leaves t ∩ S := by
  induction t with
  | leaf a =>
    by_cases ha : a ∈ S <;> simp [restrict, optLeaves, leaves, ha]
  | fork l r ihl ihr =>
    simp [restrict, optLeaves_join, ihl, ihr, leaves, Finset.union_inter_distrib_right]

/-- Pruning has exactly the nonempty intersections of the original clusters. -/
theorem clusters_restrict (t : Tree α) (S B : Finset α) :
    B ∈ optClusters (restrict t S) ↔
      ∃ A ∈ clusters t, A ∩ S = B ∧ B.Nonempty := by
  induction t with
  | leaf a =>
    by_cases ha : a ∈ S
    · simp [restrict, optClusters, Option.elim, clusters, ha]
      constructor
      · rintro rfl
        simp
      · exact fun h => h.1.symm
    · simp [restrict, optClusters, Option.elim, clusters, ha, eq_comm]
  | fork l r ihl ihr =>
    rw [restrict, mem_optClusters_join]
    constructor
    · rintro (h | h | ⟨h, hne⟩)
      · obtain ⟨A, hA, he, hn⟩ := ihl.mp h
        exact ⟨A, left_cluster hA, he, hn⟩
      · obtain ⟨A, hA, he, hn⟩ := ihr.mp h
        exact ⟨A, right_cluster hA, he, hn⟩
      · refine ⟨leaves (.fork l r), leaves_mem_clusters _, ?_, hne⟩
        simpa [leaves, leaves_restrict, Finset.union_inter_distrib_right] using h.symm
    · rintro ⟨A, hA, he, hn⟩
      simp only [clusters, Finset.mem_insert, Finset.mem_union] at hA
      rcases hA with ha | ha | ha
      · right; right
        refine ⟨?_, hn⟩
        simpa [ha, leaves_restrict, Finset.union_inter_distrib_right] using he.symm
      · exact Or.inl (ihl.mpr ⟨A, ha, he, hn⟩)
      · exact Or.inr (Or.inl (ihr.mpr ⟨A, ha, he, hn⟩))

def OptDisplays (t : Option (Tree α)) (a b c d : α) : Prop :=
  ∃ A ∈ optClusters t, Separates A a b c d ∨ Separates A c d a b

theorem displays_restrict (t : Tree α) (S : Finset α) (a b c d : α)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    OptDisplays (restrict t S) a b c d ↔ Displays t a b c d := by
  constructor
  · rintro ⟨B, hB, hs⟩
    obtain ⟨A, hA, he, _⟩ := (clusters_restrict t S B).mp hB
    refine ⟨A, hA, ?_⟩
    rw [← he] at hs
    simpa [Separates, ha, hb, hc, hd] using hs
  · rintro ⟨A, hA, hs⟩
    have hn : (A ∩ S).Nonempty := by
      rcases hs with h | h
      · exact ⟨a, Finset.mem_inter.mpr ⟨h.1, ha⟩⟩
      · exact ⟨c, Finset.mem_inter.mpr ⟨h.1, hc⟩⟩
    refine ⟨A ∩ S, (clusters_restrict t S (A ∩ S)).mpr ⟨A, hA, rfl, hn⟩, ?_⟩
    simpa [Separates, ha, hb, hc, hd] using hs

/-- Optional version permits the final component itself to disappear. -/
def prependOpt : List α → Option (Tree α) → Option (Tree α)
  | [], t => t
  | a :: xs, t => join (some (.leaf a)) (prependOpt xs t)

theorem prependOpt_some (xs : List α) (t : Tree α) :
    prependOpt xs (some t) = some (prepend xs t) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [prependOpt, prepend, ih, join]

theorem restrict_prepend (xs : List α) (t : Tree α) (S : Finset α) :
    restrict (prepend xs t) S = prependOpt (xs.filter (fun a => a ∈ S)) (restrict t S) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : a ∈ S <;>
      simp [prepend, restrict, ha, ih, prependOpt, join]

theorem restrict_comb (xs : List α) (last : α) (S : Finset α) :
    restrict (comb xs last) S = prependOpt (xs.filter (fun a => a ∈ S))
      (if last ∈ S then some (.leaf last) else none) := by
  exact restrict_prepend xs (.leaf last) S

end AstralHierarchy
