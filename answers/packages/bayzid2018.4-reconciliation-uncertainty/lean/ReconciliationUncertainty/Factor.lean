module

public import ReconciliationUncertainty.Local

@[expose] public noncomputable section

namespace ReconciliationUncertainty
open ReconciliationUncertainty.Tree

section
variable {α : Type} [DecidableEq α]

private lemma outside_depth (S : Tree α) (C : Finset α) (h : ¬ C ⊆ support S) :
    mappedDepth S C = 0 := by
  cases S with
  | leaf x => simp [mappedDepth, ancestorPath]
  | node a b =>
    rw [nodeLabels] at h
    have na : ¬ C ⊆ support a := fun t => h (t.trans Finset.subset_union_left)
    have nb : ¬ C ⊆ support b := fun t => h (t.trans Finset.subset_union_right)
    simp [mappedDepth, ancestorPath, na, nb]

private lemma root_step (S : Tree α) (C : Finset α) :
    (ancestorPath C S).length = mappedDepth S C + 1 := by
  cases S <;> simp [ancestorPath, mappedDepth]

private def hit (C X : Finset α) : ℝ := if C ⊆ X then 1 else 0

private lemma depth_sum (S : Tree α) (hs : (leaves S).Nodup)
    (C : Finset α) (hc : C.Nonempty) :
    ((localSplits S).map fun p => hit C p.1 + hit C p.2).sum = (mappedDepth S C : ℝ) := by
  induction S with
  | leaf x => simp [localSplits, mappedDepth, ancestorPath]
  | node u v hu hv =>
    obtain ⟨a,b,d⟩ := separateChildren hs
    simp only [localSplits, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      hu a, hv b]
    unfold hit
    by_cases l : C ⊆ support u
    · have r := excludeSide d hc l
      simp only [l, r, ite_true, ite_false, outside_depth v C r]
      rw [show mappedDepth (node u v) C = mappedDepth u C + 1 by
        rw [mappedDepth, ancestorPath, ite_eq_left l, List.length_cons, root_step]; omega]
      simp [add_comm]
    by_cases r : C ⊆ support v
    · simp only [l, r, ite_true, ite_false, outside_depth u C l]
      rw [show mappedDepth (node u v) C = mappedDepth v C + 1 by
        rw [mappedDepth, ancestorPath, ite_eq_right l, ite_eq_left r, List.length_cons, root_step]; omega]
      simp [add_comm]
    simp [outside_depth v C r, outside_depth u C l, show mappedDepth (node u v) C = 0 by
      simp [mappedDepth, ancestorPath, l, r], l, r]

private def spanAt (C : Finset α) (p : Finset α × Finset α) : ℝ :=
  if C ⊆ p.1 ∪ p.2 ∧ ¬ C ⊆ p.1 ∧ ¬ C ⊆ p.2 then 1 else 0

private lemma span_sum (S : Tree α) (hs : (leaves S).Nodup) (C : Finset α)
    (hc : C.Nonempty) (many : ∀ x, ¬ C ⊆ {x}) :
    ((localSplits S).map (spanAt C)).sum = hit C (support S) := by
  induction S with
  | leaf x => simp [localSplits, hit, support, leaves, many x]
  | node u v hu hv =>
    obtain ⟨a,b,d⟩ := separateChildren hs
    simp only [localSplits, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      hu a, hv b, nodeLabels, hit, spanAt]
    by_cases l : C ⊆ support u
    · simp [l, excludeSide d hc l, l.trans (Finset.subset_union_left (s₂ := support v))]
    by_cases r : C ⊆ support v
    · simp [l, r, r.trans (Finset.subset_union_right (s₁ := support u))]
    simp [l,r]

private def side (a b : Finset α) (p : Finset α × Finset α) : ℝ :=
  if (a ⊆ p.1 ∧ b ⊆ p.2) ∨ (b ⊆ p.1 ∧ a ⊆ p.2) then 1 else 0

private lemma side_sum (S : Tree α) (hs : (leaves S).Nodup)
    (a b : Finset α) (ha : a.Nonempty) (hb : b.Nonempty) (cov : a ∪ b ⊆ support S) :
    ((localSplits S).map (side a b)).sum = if localDup S a b then 0 else 1 := by
  have ne : (a ∪ b).Nonempty := ha.mono Finset.subset_union_left
  have convert : ((localSplits S).map (side a b)) =
      (localSplits S).map fun p => if localDup S a b then (0 : ℝ) else spanAt (a ∪ b) p := by
    refine List.map_congr_left fun ⟨x,y⟩ hp => ?_
    simp only [side, ← spec_at_split S hs x y hp a b ha hb cov,
      mapping_at_split S hs x y hp _ ne cov, spanAt]
    cases localDup S a b <;> simp
  rw [convert]
  cases h : localDup S a b with
  | true => simp
  | false =>
    have many : ∀ x, ¬ a ∪ b ⊆ {x} := by
      intro x hx
      have eq : a ∪ b = a := by
        obtain ⟨z,hz⟩ := ha
        have ex : z = x := Finset.mem_singleton.mp (hx (Finset.mem_union_left _ hz))
        exact Finset.Subset.antisymm (hx.trans (Finset.singleton_subset_iff.mpr (ex ▸ hz)))
          Finset.subset_union_left
      simp [localDup, eq] at h
    simpa [hit, cov] using span_sum S hs _ ne many

private def crosses (a b X : Finset α) : ℝ :=
  if a ∪ b ⊆ X then 0 else (if a ⊆ X then 1 else 0) + (if b ⊆ X then 1 else 0)

private lemma crosses_eq (a b X : Finset α) :
    crosses a b X = hit a X + hit b X - 2 * hit (a ∪ b) X := by
  by_cases p : a ⊆ X <;> by_cases q : b ⊆ X <;>
    norm_num [crosses, hit, Finset.union_subset_iff, p, q]

private lemma net (a b : Finset α) (ha : a.Nonempty) (hb : b.Nonempty)
    (p : Finset α × Finset α) (dis : Disjoint p.1 p.2) :
    2 * side a b p ≤ crosses a b p.1 + crosses a b p.2 := by
  unfold side
  split
  · rename_i h
    rcases h with ⟨l, r⟩ | ⟨l, r⟩
    · norm_num [crosses, Finset.union_subset_iff, l, r, excludeSide dis ha l, excludeSide dis.symm hb r]
    · norm_num [crosses, Finset.union_subset_iff, l, r, excludeSide dis hb l, excludeSide dis.symm ha r]
  · unfold crosses
    split_ifs <;> norm_num

private lemma sub_sum {ι : Type} (xs : List ι) (f g : ι → ℝ) :
    (xs.map fun x => f x - g x).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma cross_total (S : Tree α) (hs : (leaves S).Nodup)
    (a b : Finset α) (ha : a.Nonempty) (hb : b.Nonempty) :
    ((localSplits S).map fun p => crosses a b p.1 + crosses a b p.2).sum =
    (mappedDepth S a : ℝ) + mappedDepth S b - 2 * mappedDepth S (a ∪ b) := by
  have eq : (localSplits S).map (fun p => crosses a b p.1 + crosses a b p.2) =
      (localSplits S).map (fun p => (hit a p.1 + hit a p.2) + (hit b p.1 + hit b p.2)
         - 2 * (hit (a ∪ b) p.1 + hit (a ∪ b) p.2)) := by
    refine List.map_congr_left fun _ _ => ?_
    rw [crosses_eq, crosses_eq]
    ring
  rw [eq, sub_sum, List.sum_map_add, List.sum_map_mul_left, depth_sum S hs _ ha,
    depth_sum S hs _ hb, depth_sum S hs _ (ha.mono Finset.subset_union_left)]

private lemma sum_le {ι : Type} (xs : List ι) (f g : ι → ℝ) (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private lemma pair_total (S : Tree α) (hs : (leaves S).Nodup)
    (a b : Finset α) (ha : a.Nonempty) (hb : b.Nonempty) (cov : a ∪ b ⊆ support S)
    (d l : ℝ) :
    d * (if localDup S a b then 1 else 0) + l * (localLoss S a b : ℝ) =
      d + ((localSplits S).map fun p =>
        l * (crosses a b p.1 + crosses a b p.2) - (d+2*l) * side a b p).sum := by
  have h := sum_le (localSplits S) (fun p => 2 * side a b p)
    (fun p => crosses a b p.1 + crosses a b p.2)
    (fun p hp => net a b ha hb p (splitDisjoint hs hp))
  rw [List.sum_map_mul_left, side_sum S hs _ _ ha hb cov, cross_total S hs _ _ ha hb] at h
  rw [sub_sum, List.sum_map_mul_left, List.sum_map_mul_left,
    side_sum S hs _ _ ha hb cov, cross_total S hs _ _ ha hb, localLoss]
  have enough : 2 * mappedDepth S (a ∪ b) + (if localDup S a b then 0 else 2) ≤
      mappedDepth S a + mappedDepth S b := by
    have h' : (2 : ℝ) * mappedDepth S (a ∪ b) + (if localDup S a b then 0 else 2) ≤
        (mappedDepth S a : ℝ) + mappedDepth S b := by
      cases hD : localDup S a b <;> rw [hD] at h <;> norm_num at h ⊢ <;> linarith
    exact_mod_cast h'
  rw [Nat.cast_sub enough]
  cases localDup S a b <;> norm_num
  ring

private lemma swap_sum {ι κ : Type} (xs : List ι) (ys : List κ) (f : ι → κ → ℝ) :
    (xs.map fun x => (ys.map (f x)).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.sum_map_add, ih]

private lemma side_count (xs : List (Finset α × Finset α)) (p : Finset α × Finset α) :
    (xs.map fun x => side x.1 x.2 p).sum =
      ((xs.filter fun x => decide ((x.1 ⊆ p.1 ∧ x.2 ⊆ p.2) ∨ (x.2 ⊆ p.1 ∧ x.1 ⊆ p.2))).length : ℝ) := by
  rw [← List.countP_eq_length_filter]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.map_cons, List.sum_cons, ih]
    simp [side, Nat.cast_ite, add_comm]

private lemma stem_sum (S : Tree α) (hs : (leaves S).Nodup)
    (G : Tree α) (stem : Bool) (l : ℝ) :
    (if stem then l * (mappedDepth S (support G) : ℝ) else 0) =
    ((localSplits S).map fun p => l * ((if stem = true ∧ support G ⊆ p.1 then 1 else 0) +
      (if stem = true ∧ support G ⊆ p.2 then 1 else 0))).sum := by
  cases stem
  · simp
  · rw [List.sum_map_mul_left, ← depth_sum S hs _ (labelsNonempty G)]
    simp [hit]

private def charge (G : Tree α) (stem : Bool) (d l : ℝ)
    (p : Finset α × Finset α) : ℝ :=
  l * (directCrossings G p.1 stem + directCrossings G p.2 stem) - (d+2*l) *
    ((localSplits G).filter fun x => decide ((x.1 ⊆ p.1 ∧ x.2 ⊆ p.2) ∨
      (x.2 ⊆ p.1 ∧ x.1 ⊆ p.2))).length

private lemma single_cost (S : Tree α) (hs : (leaves S).Nodup) (G : Tree α)
    (cov : support G ⊆ support S) (stem : Bool) (d l : ℝ) :
    directCost S G stem d l =
      d * (((localSplits G).filter fun p => decide (p.1 ∪ p.2 ⊆ support S)).length : ℝ) +
        ((localSplits S).map (charge G stem d l)).sum := by
  let f := fun (x p : Finset α × Finset α) =>
    l * (crosses x.1 x.2 p.1 + crosses x.1 x.2 p.2) - (d+2*l) * side x.1 x.2 p
  have eq : ((localSplits G).map fun p =>
      d * (if localDup S p.1 p.2 then 1 else 0) + l * (localLoss S p.1 p.2 : ℝ)) =
      (localSplits G).map (fun x => d + ((localSplits S).map (f x)).sum) := by
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨a,b,c⟩ := splitSub hx
    exact pair_total S hs _ _ a b (c.trans cov) d l
  have full : ((localSplits G).filter fun p => decide (p.1 ∪ p.2 ⊆ support S)) =
      localSplits G := List.filter_eq_self.mpr fun x hx =>
        decide_eq_true ((splitSub hx).2.2.trans cov)
  rw [directCost, eq, full, List.sum_map_add, swap_sum _ _ f, stem_sum S hs G, add_assoc,
    ← List.sum_map_add]
  congr 1
  · simp [mul_comm]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  unfold charge f
  rw [sub_sum, List.sum_map_mul_left, List.sum_map_mul_left, List.sum_map_add, side_count]
  unfold directCrossings crosses
  ring

private lemma law_cost (S : Tree α) (hs : (leaves S).Nodup) (P : Law α)
    (cov : ∀ p ∈ P, support p.2 ⊆ support S) (stem : Bool) (d l : ℝ) :
    avg P (fun G => directCost S G stem d l) = expectedCost P stem d l S := by
  have direct : avg P (fun G => directCost S G stem d l) =
      d * internalWithin P (support S) +
        ((localSplits S).map fun p => avg P (fun G => charge G stem d l p)).sum := by
    induction P with
    | nil => simp [avg, internalWithin]
    | cons x xs ih =>
      have eq := ih (fun y hy => cov y (List.mem_cons_of_mem _ hy))
      simp only [avg, internalWithin, List.map_cons, List.sum_cons, List.sum_map_add,
        List.sum_map_mul_left] at eq ⊢
      rw [single_cost S hs x.2 (cov x List.mem_cons_self)]
      rw [eq]
      ring
  rw [direct, expectedCost]
  congr 2
  refine List.map_congr_left fun p _ => ?_
  rw [← crossing_exposure P p.1, ← crossing_exposure P p.2]
  clear direct cov
  unfold charge avg speciations
  induction P with
  | nil => simp [avg]
  | cons x xs ih =>
    simp only [avg, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

end

theorem expected_factorization {α β : Type} [DecidableEq β] (P : Law α) (σ : α → β)
    (S : Tree β) (_hα : ∀ p ∈ P, (leaves p.2).Nodup)
    (hS : (leaves S).Nodup) (hcover : ∀ p ∈ P, support (project σ p.2) ⊆ support S)
    (stem : Bool) (d l : ℝ) :
    avg P (fun G => directCost S (project σ G) stem d l) =
      expectedCost (P.map fun p => (p.1, project σ p.2)) stem d l S := by
  let Q := P.map fun p => (p.1, project σ p.2)
  have cover : ∀ p ∈ Q, support p.2 ⊆ support S := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hcover q hq
  rw [← law_cost S hS Q cover]
  simp [avg, Q, Function.comp_def]

end ReconciliationUncertainty
