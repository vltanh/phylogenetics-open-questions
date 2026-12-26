module

public import ReconciliationUncertainty.Cross

@[expose] public section

namespace ReconciliationUncertainty

open ReconciliationUncertainty.Tree

section
variable {α : Type} [DecidableEq α]

lemma nodeLabels (a b : Tree α) : support (node a b) = support a ∪ support b := by
  simp [support, leaves]

lemma labelsNonempty (S : Tree α) : (support S).Nonempty := by
  induction S with
  | leaf x => simp [support, leaves]
  | node a b ha _ => rw [nodeLabels]; exact ha.mono Finset.subset_union_left

lemma splitSub {S : Tree α} {X Y : Finset α} (h : (X, Y) ∈ localSplits S) :
    X.Nonempty ∧ Y.Nonempty ∧ X ∪ Y ⊆ support S := by
  induction S with
  | leaf x => simp [localSplits] at h
  | node a b ha hb =>
    rw [nodeLabels]
    simp only [localSplits, List.mem_append, List.mem_cons, Prod.mk.injEq] at h
    rcases h with (⟨rfl, rfl⟩ | h) | h
    · exact ⟨labelsNonempty _, labelsNonempty _, Finset.Subset.refl _⟩
    · obtain ⟨p, q, r⟩ := ha h
      exact ⟨p, q, r.trans Finset.subset_union_left⟩
    · obtain ⟨p, q, r⟩ := hb h
      exact ⟨p, q, r.trans Finset.subset_union_right⟩

lemma separateChildren {a b : Tree α} (h : (leaves (node a b)).Nodup) :
    (leaves a).Nodup ∧ (leaves b).Nodup ∧ Disjoint (support a) (support b) := by
  obtain ⟨p, q, r⟩ := List.nodup_append.mp h
  exact ⟨p, q, Finset.disjoint_left.mpr fun x hx hy =>
    r x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl⟩

lemma splitDisjoint {S : Tree α} (hs : (leaves S).Nodup)
    {X Y : Finset α} (h : (X, Y) ∈ localSplits S) : Disjoint X Y := by
  induction S with
  | leaf x => simp [localSplits] at h
  | node a b ha hb =>
    obtain ⟨p, q, r⟩ := separateChildren hs
    simp only [localSplits, List.mem_append, List.mem_cons, Prod.mk.injEq] at h
    rcases h with (⟨rfl, rfl⟩ | h) | h
    · exact r
    · exact ha p h
    · exact hb q h

omit [DecidableEq α] in
lemma excludeSide {X Y C : Finset α} (d : Disjoint X Y)
    (ne : C.Nonempty) (left : C ⊆ X) : ¬ C ⊆ Y := by
  obtain ⟨x, hx⟩ := ne
  exact fun right => Finset.disjoint_left.mp d (left hx) (right hx)

private lemma lastPath (S : Tree α) (C D : Finset α) :
    (ancestorPath C S).getLastD D = mapping S C := by
  cases S <;> simp only [mapping, ancestorPath, List.getLastD_cons]

private lemma nodeMap (a b : Tree α) (C : Finset α) :
    mapping (node a b) C = if C ⊆ support a then mapping a C
      else if C ⊆ support b then mapping b C else support a ∪ support b := by
  rw [mapping, ancestorPath, List.getLastD_cons]
  split_ifs <;> first | exact lastPath _ _ _ | rfl

private lemma mapBounds {S : Tree α} {C : Finset α} (h : C ⊆ support S) :
    C ⊆ mapping S C ∧ mapping S C ⊆ support S := by
  induction S with
  | leaf x => simpa [support, leaves, mapping, ancestorPath] using h
  | node a b ha hb =>
    rw [nodeLabels] at h
    rw [nodeLabels, nodeMap]
    split_ifs with l r
    · exact ⟨(ha l).1, (ha l).2.trans Finset.subset_union_left⟩
    · exact ⟨(hb r).1, (hb r).2.trans Finset.subset_union_right⟩
    · exact ⟨h, Finset.Subset.refl _⟩

end

theorem mapping_at_split {α : Type} [DecidableEq α] (S : Tree α)
    (hs : (leaves S).Nodup) (X Y : Finset α) (h : (X, Y) ∈ localSplits S)
    (C : Finset α) (ne : C.Nonempty) (cov : C ⊆ support S) :
    mapping S C = X ∪ Y ↔ C ⊆ X ∪ Y ∧ ¬ C ⊆ X ∧ ¬ C ⊆ Y := by
  by_cases within : C ⊆ X ∪ Y
  · induction S with
    | leaf x => simp [localSplits] at h
    | node a b ha hb =>
      obtain ⟨p, q, d⟩ := separateChildren hs
      simp only [localSplits, List.mem_append, List.mem_cons, Prod.mk.injEq] at h
      rw [nodeMap]
      rcases h with (⟨rfl, rfl⟩ | h) | h
      · split_ifs with l r
        · have diff : mapping a C ≠ support a ∪ support b := by
            intro eq
            apply excludeSide d.symm (labelsNonempty b) (Finset.Subset.refl _)
            exact Finset.subset_union_right.trans (eq ▸ (mapBounds l).2)
          simp [diff, l]
        · have diff : mapping b C ≠ support a ∪ support b := by
            intro eq
            apply excludeSide d (labelsNonempty a) (Finset.Subset.refl _)
            exact Finset.subset_union_left.trans (eq ▸ (mapBounds r).2)
          simp [diff, r]
        · simp [l, r, within]
      · have l := within.trans (splitSub h).2.2
        rw [ite_eq_left l]
        exact ha p h l
      · have r := within.trans (splitSub h).2.2
        rw [ite_eq_right (excludeSide d.symm ne r), ite_eq_left r]
        exact hb q h r
  · have diff : mapping S C ≠ X ∪ Y := by
      intro eq
      exact within (eq ▸ (mapBounds cov).1)
    simp [diff, within]

theorem spec_at_split {α : Type} [DecidableEq α] (S : Tree α)
    (hs : (leaves S).Nodup) (X Y : Finset α) (h : (X, Y) ∈ localSplits S)
    (a b : Finset α) (ha : a.Nonempty) (hb : b.Nonempty) (cov : a ∪ b ⊆ support S) :
    mapping S (a ∪ b) = X ∪ Y ∧ localDup S a b = false ↔
      (a ⊆ X ∧ b ⊆ Y) ∨ (b ⊆ X ∧ a ⊆ Y) := by
  have ma := mapping_at_split S hs X Y h a ha (Finset.subset_union_left.trans cov)
  have mb := mapping_at_split S hs X Y h b hb (Finset.subset_union_right.trans cov)
  have mp := mapping_at_split S hs X Y h _ (ha.mono Finset.subset_union_left) cov
  have d := splitDisjoint hs h
  constructor
  · rintro ⟨eq, spec⟩
    obtain ⟨inside, nx, ny⟩ := mp.mp eq
    obtain ⟨ac, bc⟩ := Finset.union_subset_iff.mp inside
    simp only [Finset.union_subset_iff] at nx ny
    simp only [localDup, eq, decide_eq_false_iff_not, eq_comm (a := X ∪ Y), ma, mb,
      ac, bc] at spec
    grind only
  · intro sides
    have ax := excludeSide d ha
    have bx := excludeSide d hb
    have ac : a ⊆ X ∪ Y := sides.elim
      (fun m => m.1.trans Finset.subset_union_left) (fun m => m.2.trans Finset.subset_union_right)
    have bc : b ⊆ X ∪ Y := sides.elim
      (fun m => m.2.trans Finset.subset_union_right) (fun m => m.1.trans Finset.subset_union_left)
    have eq : mapping S (a ∪ b) = X ∪ Y := by
      apply mp.mpr
      simp only [Finset.union_subset_iff]
      grind only
    refine ⟨eq, ?_⟩
    simp only [localDup, eq, decide_eq_false_iff_not, eq_comm (a := X ∪ Y), ma, mb]
    grind only

private lemma partitionFilter {α : Type} (xs : List α) (f g h u v : α → Bool)
    (part : ∀ x ∈ xs, (if f x then 1 else 0 : ℕ) =
      (if g x then 1 else 0) + (if h x then 1 else 0) +
      (if u x then 1 else 0) + (if v x then 1 else 0)) :
    (xs.filter f).length = (xs.filter g).length + (xs.filter h).length +
      (xs.filter u).length + (xs.filter v).length := by
  simp only [← List.countP_eq_length_filter]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    have rest := ih fun y h => part y (List.mem_cons_of_mem x h)
    rw [part x List.mem_cons_self, rest]
    omega

private lemma localPartition {α : Type} [DecidableEq α] (S G : Tree α)
    (hs : (leaves S).Nodup) (cov : support G ⊆ support S)
    (X Y : Finset α) (h : (X, Y) ∈ localSplits S) :
    ((localSplits G).filter (fun p => decide (p.1 ∪ p.2 ⊆ X ∪ Y))).length =
      ((localSplits G).filter (fun p => decide (p.1 ∪ p.2 ⊆ X))).length +
      ((localSplits G).filter (fun p => decide (p.1 ∪ p.2 ⊆ Y))).length +
      directSpecAt S G (X ∪ Y) + directDupAt S G (X ∪ Y) := by
  unfold directSpecAt directDupAt
  apply partitionFilter
  rintro ⟨a, b⟩ hab
  obtain ⟨ha, _, sub⟩ := splitSub hab
  have ne : (a ∪ b).Nonempty := ha.mono Finset.subset_union_left
  have eq := mapping_at_split S hs X Y h _ ne (sub.trans cov)
  have d := excludeSide (splitDisjoint hs h) ne
  have x : a ∪ b ⊆ X → a ∪ b ⊆ X ∪ Y := fun t => t.trans Finset.subset_union_left
  have y : a ∪ b ⊆ Y → a ∪ b ⊆ X ∪ Y := fun t => t.trans Finset.subset_union_right
  simp only [decide_eq_true_eq, eq]
  grind only

private lemma specLength {α : Type} [DecidableEq α] (S G : Tree α)
    (hs : (leaves S).Nodup) (cov : support G ⊆ support S)
    (X Y : Finset α) (h : (X, Y) ∈ localSplits S) :
    directSpecAt S G (X ∪ Y) = ((localSplits G).filter (fun p =>
      decide ((p.1 ⊆ X ∧ p.2 ⊆ Y) ∨ (p.2 ⊆ X ∧ p.1 ⊆ Y)))).length := by
  unfold directSpecAt
  apply congrArg List.length
  apply List.filter_congr
  rintro ⟨a, b⟩ hab
  obtain ⟨ha, hb, sub⟩ := splitSub hab
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  exact spec_at_split S hs X Y h a b ha hb (sub.trans cov)

theorem local_event_counts {α : Type} [DecidableEq α] (P : Law α)
    (S : Tree α) (hS : (leaves S).Nodup)
    (hcover : ∀ p ∈ P, support p.2 ⊆ support S)
    (X Y : Finset α) (split : (X, Y) ∈ localSplits S) (stem : Bool) :
    avg P (fun G => directCrossings G X stem) = exposure P stem X ∧
    avg P (fun G => directCrossings G Y stem) = exposure P stem Y ∧
    avg P (fun G => (directSpecAt S G (X ∪ Y) : ℝ)) = speciations P X Y ∧
    avg P (fun G => (directDupAt S G (X ∪ Y) : ℝ)) =
      internalWithin P (X ∪ Y) - internalWithin P X - internalWithin P Y - speciations P X Y := by
  refine ⟨crossing_exposure P X stem, crossing_exposure P Y stem, ?_⟩
  induction P with
  | nil => simp [avg, internalWithin, speciations]
  | cons p ps ih =>
    have cov := hcover p List.mem_cons_self
    obtain ⟨h₁, h₂⟩ := ih fun q h => hcover q (List.mem_cons_of_mem p h)
    simp only [internalWithin, speciations, avg, List.map_cons, List.sum_cons] at h₁ h₂ ⊢
    rw [localPartition S p.2 hS cov X Y split, specLength S p.2 hS cov X Y split, h₁, h₂]
    push_cast
    constructor
    · rfl
    · ring

private lemma singletonMap {α : Type} [DecidableEq α] (S : Tree α)
    (x : α) (hx : x ∈ support S) : mapping S {x} = {x} := by
  induction S with
  | leaf y =>
    simp [support, leaves] at hx
    simp [mapping, ancestorPath, hx]
  | node a b ha hb =>
    simp only [nodeMap, Finset.singleton_subset_iff]
    rw [nodeLabels, Finset.mem_union] at hx
    by_cases l : x ∈ support a
    · rw [ite_eq_left l, ha l]
    · have r := hx.resolve_left l
      rw [ite_eq_right l, ite_eq_left r, hb r]

theorem leaf_duplications {α : Type} [DecidableEq α] (P : Law α)
    (S : Tree α) (hcover : ∀ p ∈ P, support p.2 ⊆ support S) (x : α) :
    avg P (fun G => (directDupAt S G {x} : ℝ)) = internalWithin P {x} := by
  unfold internalWithin avg
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have eq : directDupAt S p.2 {x} =
      ((localSplits p.2).filter (fun pair => decide (pair.1 ∪ pair.2 ⊆ {x}))).length := by
    unfold directDupAt
    apply congrArg List.length
    apply List.filter_congr
    rintro ⟨a, b⟩ hab
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    obtain ⟨ha, _, sub⟩ := splitSub hab
    have cov := sub.trans (hcover p hp)
    constructor
    · rintro ⟨h, _⟩
      exact (mapBounds cov).1.trans h.subset
    · intro h
      have c : a ∪ b = {x} :=
        (Finset.subset_singleton_iff.mp h).resolve_left (ha.mono Finset.subset_union_left).ne_empty
      have la : a = {x} :=
        (Finset.subset_singleton_iff.mp (Finset.subset_union_left.trans h)).resolve_left ha.ne_empty
      have hx : x ∈ support S := cov (by simp [c])
      refine ⟨?_, decide_eq_true (Or.inl ?_)⟩
      · exact (congrArg (mapping S) c).trans (singletonMap S x hx)
      · exact congrArg (mapping S) (c.trans la.symm)
  simp only [eq]

private lemma countBound {β : Type} (xs : List β) (q : β → Bool) (f : β → ℝ)
    (point : ∀ x ∈ xs, (if q x then 1 else 0 : ℝ) ≤ f x) :
    ((xs.filter q).length : ℝ) ≤ (xs.map f).sum := by
  rw [← List.countP_eq_length_filter]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, add_comm]
    exact add_le_add (point x List.mem_cons_self) (ih fun y e => point y (List.mem_cons_of_mem x e))

theorem speciation_le_crossings {α : Type} [DecidableEq α] (S G : Tree α)
    (hs : (leaves S).Nodup) (cov : support G ⊆ support S)
    (X Y : Finset α) (h : (X, Y) ∈ localSplits S) (U : Finset α)
    (side : U = X ∨ U = Y) (stem : Bool) :
    (directSpecAt S G (X ∪ Y) : ℝ) ≤ directCrossings G U stem := by
  unfold directCrossings directSpecAt
  apply le_add_of_le_of_nonneg _ (by split <;> norm_num)
  apply countBound
  rintro ⟨a, b⟩ hab
  obtain ⟨ha, hb, sub⟩ := splitSub hab
  have cover := sub.trans cov
  simp only [decide_eq_true_eq]
  split_ifs with s within l r
  all_goals norm_num
  all_goals
    obtain ⟨_, nx, ny⟩ := (mapping_at_split S hs X Y h _
      (ha.mono Finset.subset_union_left) cover).mp s.1
    have sides := (spec_at_split S hs X Y h a b ha hb cover).mp s
    grind only

private lemma averageDiff {α : Type} (P : Law α) (f g : Tree α → ℝ) :
    avg P (fun G => f G - g G) = avg P f - avg P g := by
  induction P with
  | nil => simp [avg]
  | cons p ps ih =>
    simp only [avg, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem sister_losses {α : Type} [DecidableEq α] (P : Law α)
    (S : Tree α) (hS : (leaves S).Nodup)
    (hcover : ∀ p ∈ P, support p.2 ⊆ support S)
    (X Y : Finset α) (split : (X, Y) ∈ localSplits S) (stem : Bool) :
    avg P (fun G => directCrossings G Y stem - (directSpecAt S G (X ∪ Y) : ℝ)) =
      exposure P stem Y - speciations P X Y ∧
    avg P (fun G => directCrossings G X stem - (directSpecAt S G (X ∪ Y) : ℝ)) =
      exposure P stem X - speciations P X Y := by
  obtain ⟨left, right, spec, _⟩ := local_event_counts P S hS hcover X Y split stem
  rw [averageDiff, averageDiff, left, right, spec]
  exact ⟨rfl, rfl⟩

end ReconciliationUncertainty
