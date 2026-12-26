module

public import ReconciliationUncertainty.Defs

public section

namespace ReconciliationUncertainty

open ReconciliationUncertainty.Tree

private abbrev PairSplit (α : Type) := Finset α × Finset α

private noncomputable def localTotal {α : Type} [DecidableEq α] (P : Law α)
    (f : PairSplit α → ℝ) : ℝ :=
  avg P (fun G => ((localSplits G).map f).sum)

private lemma split_peel {α : Type} [DecidableEq α] (P : Law α) (f : PairSplit α → ℝ)
    (symm : ∀ a b, f (a,b) = f (b,a)) (a b : Finset α) :
    localTotal P f = f (a,b) * splitMass P a b +
      localTotal P (fun z => if unorderedMatch a b z then 0 else f z) := by
  have peel (l : List (PairSplit α)) :
      (l.map f).sum = f (a,b) * ((l.filter fun z => decide (unorderedMatch a b z)).length : ℝ) +
        (l.map fun z => if unorderedMatch a b z then 0 else f z).sum := by
    induction l with
    | nil => simp
    | cons z l ih =>
      by_cases hz : unorderedMatch a b z
      · have eq : f z = f (a,b) := by
          rcases hz with rfl | rfl
          · rfl
          · exact symm _ _
        simp [hz, eq, ih]
        ring
      · simp [hz, ih]
        ring
  unfold localTotal splitMass avg
  induction P with
  | nil => simp
  | cons z P ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [peel, ih]
    ring

private lemma split_score_within {α : Type} [DecidableEq α] (P Q : Law α)
    (same : ∀ A B, splitMass P A B = splitMass Q A B) (s : Finset (PairSplit α))
    (f : PairSplit α → ℝ) (symm : ∀ a b, f (a,b) = f (b,a))
    (cover : ∀ p ∈ P ++ Q, ∀ z ∈ localSplits p.2, f z ≠ 0 → z ∈ s) :
    localTotal P f = localTotal Q f := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have zero (R : Law α) (h : ∀ p ∈ R, p ∈ P ++ Q) : localTotal R f = 0 := by
      unfold localTotal avg
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      apply mul_eq_zero_of_right
      apply List.sum_eq_zero
      intro u hu
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
      by_contra hn
      exact Finset.notMem_empty z (cover _ (h _ hp) _ hz hn)
    rw [zero P (fun _ hp => List.mem_append.mpr (.inl hp)),
      zero Q (fun _ hp => List.mem_append.mpr (.inr hp))]
  | @insert z s _ ih =>
    rcases z with ⟨a,b⟩
    rw [split_peel P f symm a b, split_peel Q f symm a b, same]
    congr 1
    apply ih
    · intro u v
      have eq : unorderedMatch a b (u,v) ↔ unorderedMatch a b (v,u) := by
        simp only [unorderedMatch, Prod.mk.injEq]
        tauto
      simp only [eq, symm u v]
    · intro p hp w hw hn
      have ne : w ≠ (a,b) := fun eq => hn (ite_eq_left (Or.inl eq))
      have nz : f w ≠ 0 := fun eq => hn (by simp [eq])
      exact (Finset.mem_insert.mp (cover _ hp _ hw nz)).resolve_left ne

theorem preserves_split_score {α : Type} [DecidableEq α] (P Q : Law α)
    (same : ∀ A B, splitMass P A B = splitMass Q A B)
    (f : Finset α × Finset α → ℝ) (symm : ∀ a b, f (a,b) = f (b,a)) :
    avg P (fun G => ((localSplits G).map f).sum) =
      avg Q (fun G => ((localSplits G).map f).sum) := by
  apply split_score_within P Q same ((P ++ Q).flatMap fun p => localSplits p.2).toFinset f symm
  intro p hp z hz _
  exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨p, hp, hz⟩)

private lemma image_support {α β : Type} [DecidableEq α] [DecidableEq β]
    (σ : α → β) (G : Tree α) : support (project σ G) = (support G).image σ := by
  have h : leaves (project σ G) = (leaves G).map σ := by
    induction G with
    | leaf => rfl
    | node a b ha hb => simp [project, leaves, ha, hb]
  ext x
  simp [support, h]

private lemma image_splits {α β : Type} [DecidableEq α] [DecidableEq β]
    (σ : α → β) (G : Tree α) :
    localSplits (project σ G) =
      (localSplits G).map fun z => (z.1.image σ, z.2.image σ) := by
  induction G with
  | leaf => rfl
  | node a b ha hb => simp [localSplits, project, image_support, ha, hb]

private lemma symmetric_dup {β : Type} [DecidableEq β] (S : Tree β) (A B : Finset β) :
    localDup S A B = localDup S B A := by
  unfold localDup
  rw [Finset.union_comm]
  apply decide_eq_decide.mpr
  exact or_comm

private lemma symmetric_loss {β : Type} [DecidableEq β] (S : Tree β) (A B : Finset β) :
    localLoss S A B = localLoss S B A := by
  unfold localLoss
  rw [Finset.union_comm, symmetric_dup S A B, add_comm (mappedDepth S A)]

private lemma avg_stem {α : Type} (P : Law α) (f g : Tree α → ℝ) (k : ℝ)
    (fixed : ∀ p ∈ P, g p.2 = k) :
    avg P (fun t => f t + g t) = avg P f + (P.map Prod.fst).sum * k := by
  induction P with
  | nil => simp [avg]
  | cons p P ih =>
    rw [List.forall_mem_cons] at fixed
    specialize ih fixed.2
    unfold avg at *
    simp only [List.map_cons, List.sum_cons, fixed.1, ih]
    ring

theorem preserves_direct_cost {α β : Type} [DecidableEq α] [DecidableEq β]
    (σ : α → β) (S : Tree β) (P Q : Law α)
    (same : ∀ A B, splitMass P A B = splitMass Q A B)
    (stem : Bool) (d l : ℝ)
    (roots : stem = false ∨ ((P.map Prod.fst).sum = (Q.map Prod.fst).sum ∧
      ∃ L, ∀ p ∈ P ++ Q, support p.2 = L)) :
    avg P (fun G => directCost S (project σ G) stem d l) =
      avg Q (fun G => directCost S (project σ G) stem d l) := by
  let f := fun z : Finset α × Finset α =>
    d * (if localDup S (z.1.image σ) (z.2.image σ) then 1 else 0) +
      l * (localLoss S (z.1.image σ) (z.2.image σ) : ℝ)
  have symm : ∀ A B, f (A,B) = f (B,A) := by
    intro A B
    dsimp [f]
    rw [symmetric_dup S (A.image σ), symmetric_loss S (A.image σ)]
  have heq := preserves_split_score P Q same f symm
  simp only [directCost, image_splits, List.map_map, Function.comp_def, image_support]
  rcases roots with hf | ⟨weights, L, fixed⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact heq
  · let k := if stem then l * (mappedDepth S (L.image σ) : ℝ) else 0
    let g := fun G => if stem then l * (mappedDepth S ((support G).image σ) : ℝ) else 0
    rw [avg_stem P _ g k, avg_stem Q _ g k, weights]
    · exact congrArg (· + (Q.map Prod.fst).sum * k) heq
    · intro p hp
      simp only [g, k, fixed p (List.mem_append.mpr (.inr hp))]
    · intro p hp
      simp only [g, k, fixed p (List.mem_append.mpr (.inl hp))]

private lemma telescoping_split {α : Type} [DecidableEq α]
    (h : Finset α → ℝ) (single : ∀ x, h {x} = 0) (G : Tree α) :
    ((localSplits G).map fun z => h (z.1 ∪ z.2) - h z.1 - h z.2).sum = h (support G) := by
  induction G with
  | leaf x => simp [support, leaves, localSplits, single]
  | node a b ha hb =>
    have u : support (node a b) = support a ∪ support b := by simp [support, leaves]
    simp only [localSplits, List.cons_append, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append, u, ha, hb]
    ring

private lemma avg_difference {α : Type} (P : Law α) (f g : Tree α → ℝ) :
    avg P (fun t => f t - g t) = avg P f - avg P g := by
  unfold avg
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma balance_pair {a b c d : ℝ} (h : a - b = c - d) : a - c = b - d := by
  linarith

theorem root_score_residual {α : Type} [DecidableEq α] (P Q : Law α)
    (same : ∀ A B, splitMass P A B = splitMass Q A B) (g : Finset α → ℝ) :
    avg P (fun G => g (support G)) - avg Q (fun G => g (support G)) =
      avg P (fun G => if (support G).card = 1 then g (support G) else 0) -
      avg Q (fun G => if (support G).card = 1 then g (support G) else 0) := by
  let h := fun C : Finset α => g C - if C.card = 1 then g C else 0
  have single : ∀ x, h {x} = 0 := by simp [h]
  have eq := preserves_split_score P Q same
    (fun z => h (z.1 ∪ z.2) - h z.1 - h z.2) (by
      intro a b
      dsimp only
      rw [Finset.union_comm]
      ring)
  simp only [telescoping_split h single] at eq
  unfold h at eq
  rw [avg_difference, avg_difference] at eq
  exact balance_pair eq

theorem direct_cost_residual {α β : Type} [DecidableEq α] [DecidableEq β]
    (σ : α → β) (S : Tree β) (P Q : Law α)
    (same : ∀ A B, splitMass P A B = splitMass Q A B)
    (stem : Bool) (d l : ℝ) :
    let K := fun G : Tree α =>
      if (support G).card = 1 ∧ stem = true then
        l * (mappedDepth S ((support G).image σ) : ℝ) else 0
    avg P (fun G => directCost S (project σ G) stem d l) -
      avg Q (fun G => directCost S (project σ G) stem d l) =
      avg P K - avg Q K := by
  intro K
  let g := fun C : Finset α => if stem then l * (mappedDepth S (C.image σ) : ℝ) else 0
  have expand (R : Law α) :
      avg R (fun G => directCost S (project σ G) stem d l) -
        avg R (fun G => g (support G)) =
        avg R (fun G => directCost S (project σ G) false d l) := by
    rw [← avg_difference]
    simp [directCost, g, image_support]
  have e := preserves_direct_cost σ S P Q same false d l (Or.inl rfl)
  have h := root_score_residual P Q same g
  have k : K = fun G => if (support G).card = 1 then g (support G) else 0 := by
    funext G
    by_cases hG : (support G).card = 1 <;> simp [K, hG, g]
  rw [k, ← h]
  exact balance_pair ((expand P).trans (e.trans (expand Q).symm))

theorem preserves_nonsingleton_cost {α β : Type} [DecidableEq α] [DecidableEq β]
    (σ : α → β) (S : Tree β) (P Q : Law α)
    (same : ∀ A B, splitMass P A B = splitMass Q A B)
    (multiple : ∀ p ∈ P ++ Q, 1 < (support p.2).card)
    (stem : Bool) (d l : ℝ) :
    avg P (fun G => directCost S (project σ G) stem d l) =
      avg Q (fun G => directCost S (project σ G) stem d l) := by
  let K := fun G : Tree α =>
    if (support G).card = 1 ∧ stem = true then
      l * (mappedDepth S ((support G).image σ) : ℝ) else 0
  have zero (R : Law α) (h : ∀ p ∈ R, p ∈ P ++ Q) : avg R K = 0 := by
    unfold avg
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    simp [K, (multiple p (h _ hp)).ne']
  apply sub_eq_zero.mp
  rw [direct_cost_residual σ S P Q same stem d l]
  exact sub_eq_zero.mpr ((zero P (fun _ hp => List.mem_append.mpr (.inl hp))).trans
    (zero Q (fun _ hp => List.mem_append.mpr (.inr hp))).symm)

theorem singleton_stem_gap :
    let S := node (node (leaf (0 : Fin 3)) (leaf 1)) (leaf 2)
    let P : Law (Fin 3) := [(1, leaf 0)]
    let Q : Law (Fin 3) := [(1, leaf 2)]
    (∀ A B, splitMass P A B = splitMass Q A B) ∧
      avg P (fun G => directCost S G true 1 1) = 2 ∧
      avg Q (fun G => directCost S G true 1 1) = 1 := by
  have two : mappedDepth (node (node (leaf (0 : Fin 3)) (leaf 1)) (leaf 2))
      (support (leaf 0)) = 2 := by decide +kernel
  have one : mappedDepth (node (node (leaf (0 : Fin 3)) (leaf 1)) (leaf 2))
      (support (leaf 2)) = 1 := by decide +kernel
  simp [splitMass, avg, directCost, localSplits, two, one]

private lemma side_below {α : Type} [DecidableEq α] (G : Tree α)
    (z : PairSplit α) (hz : z ∈ localSplits G) :
    z.1 ⊆ support G ∧ z.2 ⊆ support G := by
  induction G with
  | leaf => simp [localSplits] at hz
  | node a b ha hb =>
    have u : support (node a b) = support a ∪ support b := by simp [support, leaves]
    rw [u]
    simp only [localSplits, List.cons_append, List.mem_cons, List.mem_append] at hz
    rcases hz with rfl | hz | hz
    · exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩
    · exact ⟨(ha hz).1.trans Finset.subset_union_left, (ha hz).2.trans Finset.subset_union_left⟩
    · exact ⟨(hb hz).1.trans Finset.subset_union_right, (hb hz).2.trans Finset.subset_union_right⟩

private lemma separating_indicator {α : Type} [DecidableEq α] (x y : α)
    (R : PairSplit α → Prop) [DecidablePred R]
    (sep : ∀ z, R z → (x ∈ z.1 ∧ y ∈ z.2) ∨ (x ∈ z.2 ∧ y ∈ z.1))
    (G : Tree α) (nd : (leaves G).Nodup) :
    ((localSplits G).map fun z => if R z then (1 : ℝ) else 0).sum =
      if ∃ z ∈ localSplits G, R z then 1 else 0 := by
  have contains (T : Tree α) (h : ∃ z ∈ localSplits T, R z) :
      x ∈ support T ∧ y ∈ support T := by
    obtain ⟨z, hz, hR⟩ := h
    obtain ⟨hl, hr⟩ := side_below T z hz
    rcases sep z hR with h | h
    · exact ⟨hl h.1, hr h.2⟩
    · exact ⟨hr h.1, hl h.2⟩
  induction G with
  | leaf => simp [localSplits]
  | node a b ha hb =>
    rw [leaves, List.nodup_append] at nd
    have dis : ∀ t ∈ support a, t ∉ support b := by
      intro t ht ht'
      simp only [support, List.mem_toFinset] at ht ht'
      exact nd.2.2 t ht t ht' rfl
    have ex : (∃ z ∈ localSplits (node a b), R z) ↔
        R (support a, support b) ∨ (∃ z ∈ localSplits a, R z) ∨ (∃ z ∈ localSplits b, R z) := by
      simp only [localSplits, List.cons_append, List.mem_cons, List.mem_append]
      grind
    rw [if_congr ex rfl rfl]
    simp only [localSplits, List.cons_append, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append, ha nd.1, hb nd.2.1]
    by_cases root : R (support a, support b)
    · have left : ¬ ∃ z ∈ localSplits a, R z := by
        intro h
        rcases sep _ root with r | r
        · exact dis y (contains _ h).2 r.2
        · exact dis x (contains _ h).1 r.1
      have right : ¬ ∃ z ∈ localSplits b, R z := by
        intro h
        rcases sep _ root with r | r
        · exact dis x r.1 (contains _ h).1
        · exact dis y r.2 (contains _ h).2
      simp [root, left, right]
    · by_cases left : ∃ z ∈ localSplits a, R z
      · have right : ¬ ∃ z ∈ localSplits b, R z := by
          intro h
          exact dis x (contains _ left).1 (contains _ h).1
        simp [root, left, right]
      · by_cases right : ∃ z ∈ localSplits b, R z <;> simp [root, left, right]

theorem preserves_orthology {α β : Type} [DecidableEq α] [DecidableEq β]
    (σ : α → β) (S : Tree β) (P Q : Law α)
    (pValid : validCopies S P σ) (qValid : validCopies S Q σ)
    (same : ∀ A B, splitMass P A B = splitMass Q A B)
    (x y : α) (different : x ≠ y) :
    orthology σ S P x y = orthology σ S Q x y := by
  classical
  let R := fun z : Finset α × Finset α =>
    x ≠ y ∧ ((x ∈ z.1 ∧ y ∈ z.2) ∨ (x ∈ z.2 ∧ y ∈ z.1)) ∧
      localDup S (z.1.image σ) (z.2.image σ) = false
  let f := fun z => if R z then (1 : ℝ) else 0
  have symm : ∀ A B, f (A,B) = f (B,A) := by
    intro A B
    dsimp [f, R]
    simp only [symmetric_dup S (A.image σ), or_comm]
  have eq (M : Law α) (valid : validCopies S M σ) :
      orthology σ S M x y = avg M (fun G => ((localSplits G).map f).sum) := by
    unfold orthology avg
    congr 1
    apply List.map_congr_left
    intro p hp
    have h := separating_indicator x y R (fun _ h => h.2.1) p.2 (valid.2 p hp).1
    simpa only [f, R, different, true_and, ne_eq, not_false_eq_true] using congrArg (p.1 * ·) h.symm
  rw [eq P pValid, eq Q qValid]
  exact preserves_split_score P Q same f symm

end ReconciliationUncertainty
