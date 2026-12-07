module

public import CutTreeAlignment.Defs

@[expose] public section

open scoped BigOperators
open CutTreeAlignment Classical Toy

namespace CutTreeAlignmentChallenge

variable {k q : ℕ} {A V : Type*} [Fintype A] [Fintype V]
variable (T : LeafGraph k V) (metric : SymbolMetric A)

private theorem append_score (left right : Alignment k A) :
    score T metric (left ++ right) = score T metric left + score T metric right := by
  simp [score]

private theorem append_aligns {rows₁ rows₂ : Rows k A} {left right : Alignment k A}
    (hl : Aligns rows₁ left) (hr : Aligns rows₂ right) :
    Aligns (fun i => rows₁ i ++ rows₂ i) (left ++ right) := by
  refine ⟨?_, fun i => by simp [projected, ← hl.2 i, ← hr.2 i]⟩
  intro col hcol
  rcases List.mem_append.mp hcol with hl' | hr'
  · exact hl.1 col hl'
  · exact hr.1 col hr'

private theorem alignment_exists (rows : Rows k A) : ∃ cols, Aligns rows cols := by
  induction size : residues rows using Nat.strong_induction_on generalizing rows with
  | ind size ih =>
    by_cases hEmpty : ∀ i, rows i = []
    · exact ⟨[], by simp [Aligns, projected, hEmpty]⟩
    · push_neg at hEmpty
      obtain ⟨i, hi⟩ := hEmpty
      obtain ⟨a, rest, hir⟩ := List.exists_cons_of_ne_nil hi
      let tails : Rows k A := fun j => if j = i then (rows j).tail else rows j
      have hSize : residues tails < residues rows := by
        unfold residues
        apply Finset.sum_lt_sum
        · intro j _
          by_cases hj : j = i <;> simp [tails, hj, List.length_tail]
        · exact ⟨i, Finset.mem_univ i, by simp [tails, hir]⟩
      obtain ⟨cols, hc⟩ := ih (residues tails) (size ▸ hSize) tails rfl
      let next : Column k A := fun j => if j = i then some a else none
      refine ⟨next :: cols, ?_, ?_⟩
      · intro col hcol
        rcases List.mem_cons.mp hcol with rfl | hcol
        · exact ⟨i, by simp [next]⟩
        · exact hc.1 col hcol
      · intro j
        by_cases hj : j = i
        · subst j
          have hTail : projected cols i = rest := by simpa [tails, hir] using hc.2 i
          simp [projected, next, hir, show cols.filterMap (fun col => col i) = rest from hTail]
        · have hTail : projected cols j = rows j := by simpa [tails, hj] using hc.2 j
          simpa [projected, next, hj] using hTail

private theorem optimum_le {rows : Rows k A} {cols : Alignment k A}
    (h : Aligns rows cols) : optimum T metric rows ≤ score T metric cols :=
  Nat.sInf_le ⟨cols, h, rfl⟩

/-- Proposition 1, the strict measures and row invariant at a chosen split. -/
theorem split_decreases (rows : Rows k A) (cut : Fin k → ℕ) (i : Fin k)
    (hbound : ∀ j, cut j ≤ (rows j).length)
    (hinside : 0 < cut i ∧ cut i < (rows i).length) :
    residues (rowPrefix rows cut) < residues rows ∧
      residues (suffix rows cut) < residues rows ∧
      ∀ j, rowPrefix rows cut j ++ suffix rows cut j = rows j := by
  refine ⟨?_, ?_, fun j => List.take_append_drop _ _⟩
  · unfold residues
    apply Finset.sum_lt_sum
    · intro j _
      simp [rowPrefix]
    · exact ⟨i, Finset.mem_univ i, by simpa [rowPrefix, min_eq_left (hbound i)] using hinside.2⟩
  · unfold residues
    apply Finset.sum_lt_sum
    · intro j _
      simp [suffix]
    · refine ⟨i, Finset.mem_univ i, ?_⟩
      simp only [suffix, List.length_drop]
      omega

/-- Proposition 1, a finite DCA plan exists and any such plan has the stated invariants. -/
theorem dca_terminates (rows : Rows k A) (B : ℕ) (hB : 0 < B) :
    (∃ blocks, DcaPlan metric B rows blocks) ∧
      ∀ blocks, DcaPlan metric B rows blocks →
        (∀ block ∈ blocks, ∀ i, (block i).length ≤ B) ∧
        ∀ i, (blocks.map (fun block => block i)).flatten = rows i := by
  constructor
  · induction size : residues rows using Nat.strong_induction_on generalizing rows with
    | ind size ih =>
      by_cases hSmall : ∀ i, (rows i).length ≤ B
      · exact ⟨[rows], DcaPlan.stop rows hSmall⟩
      · push_neg at hSmall
        obtain ⟨j, hj⟩ := hSmall
        obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k))
          (fun i => (rows i).length) ⟨j, Finset.mem_univ j⟩
        have hlong (j : Fin k) := hi j (Finset.mem_univ j)
        let admissible : (Fin k → ℕ) → Prop := fun cut =>
          cut i = (rows i).length / 2 ∧ ∀ j, cut j ≤ (rows j).length
        let costs : Set ℕ := {c | ∃ cut, admissible cut ∧ cutExcess metric rows cut = c}
        let seed : Fin k → ℕ := fun j => if j = i then (rows i).length / 2 else 0
        have hSeed : admissible seed := by
          refine ⟨by simp [seed], fun j => ?_⟩
          by_cases he : j = i
          · subst j
            simp [seed, Nat.div_le_self]
          · simp [seed, he]
        obtain ⟨cut, ⟨hmid, hbound⟩, hcost⟩ := Nat.sInf_mem (s := costs) ⟨_, seed, hSeed, rfl⟩
        have hmax := hlong j
        have hInside : 0 < cut i ∧ cut i < (rows i).length := by omega
        have hSplit : IsSplit metric B rows cut := by
          refine ⟨i, by omega, hlong, hmid, hbound, fun other ho hb => ?_⟩
          rw [hcost]
          exact Nat.sInf_le (s := costs) ⟨other, ⟨ho.trans hmid, hb⟩, rfl⟩
        obtain ⟨hl, hr, _⟩ := split_decreases rows cut i hbound hInside
        obtain ⟨left, hp⟩ := ih _ (size ▸ hl) _ rfl
        obtain ⟨right, hs⟩ := ih _ (size ▸ hr) _ rfl
        exact ⟨left ++ right, DcaPlan.split rows cut left right hSplit hp hs⟩
  · intro blocks hp
    induction hp with
    | stop rows hsmall => simpa using hsmall
    | split rows cut left right chosen lp rp ihl ihr =>
      refine ⟨?_, fun j => ?_⟩
      · intro block hb
        exact (List.mem_append.mp hb).elim (ihl.1 block) (ihr.1 block)
      · rw [List.map_append, List.flatten_append, ihl.2, ihr.2]
        exact List.take_append_drop _ _

/-- Theorem 2, attainment of the unrestricted score on each block. -/
theorem block_optimum_attained (rows : Rows k A) :
    ∃ cols, Aligns rows cols ∧ score T metric cols = optimum T metric rows := by
  obtain ⟨cols, hc⟩ := alignment_exists rows
  have h : {n : ℕ | ∃ xs, Aligns rows xs ∧ n = score T metric xs}.Nonempty :=
    ⟨score T metric cols, cols, hc, rfl⟩
  obtain ⟨best, hb, he⟩ := Nat.sInf_mem h
  exact ⟨best, hb, he.symm⟩

/-- Theorem 2, the empty-prefix base case. -/
theorem empty_prefix_score (rows : Rows k A) :
    optimum T metric (rowPrefix rows (fun _ => 0)) = 0 := by
  have h : Aligns (rowPrefix rows (fun _ => 0)) ([] : Alignment k A) := by
    simp [Aligns, rowPrefix, projected]
  have hu := optimum_le T metric h
  simpa [score] using hu

private theorem remove_final_column (rows : Rows k A) (p : Fin k → ℕ)
    (hbound : ∀ i, p i ≤ (rows i).length) (cols : Alignment k A) (y : Column k A)
    (h : Aligns (rowPrefix rows p) (cols ++ [y])) :
    ∃ U : Finset (Fin k), consumes p U ∧
      Aligns (rowPrefix rows (previous p U)) cols ∧ y = lastColumn rows p U := by
  let U := Finset.univ.filter (fun i => (y i).isSome)
  have hU (i : Fin k) : i ∈ U ↔ (y i).isSome = true := by simp [U]
  obtain ⟨j, hj⟩ := h.1 y (by simp)
  have hRows (i : Fin k) := h.2 i
  simp only [projected, List.filterMap_append, List.filterMap_cons, List.filterMap_nil] at hRows
  have hp (i : Fin k) (iU : i ∈ U) : 0 < p i := by
    cases hy : y i with
    | none => simpa [hy] using (hU i).mp iU
    | some a =>
      have hlen := congrArg List.length (hRows i)
      simp [hy, rowPrefix, min_eq_left (hbound i)] at hlen
      omega
  have hsplit (i : Fin k) : projected cols i = rowPrefix rows (previous p U) i ∧
      y i = lastColumn rows p U i := by
    cases hy : y i with
    | none =>
      have hi : i ∉ U := by simp [hU, hy]
      have hprev : previous p U i = p i := by
        unfold previous
        rw [if_neg hi, Nat.sub_zero]
      refine ⟨?_, by simp [lastColumn, hi, hy]⟩
      simpa [hprev, rowPrefix, hy, projected] using hRows i
    | some a =>
      have hi : i ∈ U := by simp [hU, hy]
      have hlt : p i - 1 < (rows i).length := by
        have hpos := hp i hi
        have hb := hbound i
        omega
      have ht : (rows i).take (p i) = (rows i).take (p i - 1) ++ [(rows i)[p i - 1]] := by
        simpa only [Nat.sub_add_cancel (hp i hi)] using List.take_succ_eq_append_getElem hlt
      have he : projected cols i ++ [a] = (rows i).take (p i - 1) ++ [(rows i)[p i - 1]] := by
        simpa [hy, projected, rowPrefix, ht] using hRows i
      obtain ⟨hLeft, hLast⟩ := List.append_inj' he rfl
      simpa [lastColumn, previous, hi, hy, rowPrefix, List.getElem?_eq_getElem hlt] using
        And.intro hLeft hLast
  exact ⟨U, ⟨⟨j, (hU j).mpr hj⟩, hp⟩,
    ⟨fun c hc => h.1 c (List.mem_append_left _ hc), fun i => (hsplit i).1⟩,
    funext fun i => (hsplit i).2⟩

private theorem add_final_column (rows : Rows k A) (p : Fin k → ℕ)
    (hbound : ∀ i, p i ≤ (rows i).length) (U : Finset (Fin k)) (hU : consumes p U)
    (cols : Alignment k A) (hc : Aligns (rowPrefix rows (previous p U)) cols) :
    Aligns (rowPrefix rows p) (cols ++ [lastColumn rows p U]) := by
  have hlt (i : Fin k) (hi : i ∈ U) : p i - 1 < (rows i).length := by
    have hp := hU.2 i hi
    have hb := hbound i
    omega
  have hy : Aligns (fun i => (lastColumn rows p U i).toList) [lastColumn rows p U] := by
    obtain ⟨j, hj⟩ := hU.1
    refine ⟨?_, ?_⟩
    · intro col h
      simp only [List.mem_singleton] at h
      subst col
      exact ⟨j, by simp [lastColumn, hj, List.getElem?_eq_getElem (hlt j hj)]⟩
    · intro i
      cases h : lastColumn rows p U i <;> simp [projected, h]
  have he : (fun i => rowPrefix rows (previous p U) i ++ (lastColumn rows p U i).toList) =
      rowPrefix rows p := by
    funext i
    by_cases hi : i ∈ U
    · simpa [lastColumn, previous, hi, rowPrefix, List.getElem?_eq_getElem (hlt i hi),
        Nat.sub_add_cancel (hU.2 i hi)] using (List.take_succ_eq_append_getElem (hlt i hi)).symm
    · have hprev : previous p U i = p i := by
        unfold previous
        rw [if_neg hi, Nat.sub_zero]
      simp [lastColumn, hi, rowPrefix, hprev]
  rw [← he]
  exact append_aligns hc hy

/-- Theorem 2, tracing the final column gives the predecessor recurrence. -/
theorem prefix_score_recurrence (rows : Rows k A) (p : Fin k → ℕ)
    (hpos : ∃ i, 0 < p i) (hbound : ∀ i, p i ≤ (rows i).length) :
    optimum T metric (rowPrefix rows p) =
      sInf {n | ∃ U : Finset (Fin k), consumes p U ∧
        n = optimum T metric (rowPrefix rows (previous p U)) +
          columnCost T metric (lastColumn rows p U)} := by
  let costs : Set ℕ := {n | ∃ U : Finset (Fin k), consumes p U ∧
      n = optimum T metric (rowPrefix rows (previous p U)) + columnCost T metric (lastColumn rows p U)}
  change optimum T metric (rowPrefix rows p) = sInf costs
  obtain ⟨best, hb, hbest⟩ := block_optimum_attained T metric (rowPrefix rows p)
  have hne : best ≠ [] := by
    intro he
    obtain ⟨i, hi⟩ := hpos
    have hl := congrArg List.length (hb.2 i)
    simp [he, projected, rowPrefix, min_eq_left (hbound i)] at hl
    omega
  have hsnoc : ∃ cols y, best = cols ++ [y] :=
    List.reverseRecOn best (fun h => (h rfl).elim) (fun cols y _ _ => ⟨cols, y, rfl⟩) hne
  obtain ⟨cols, y, rfl⟩ := hsnoc
  obtain ⟨U, hU, hcols, hy⟩ := remove_final_column rows p hbound cols y hb
  have hFinite : costs.Nonempty := ⟨_, U, hU, rfl⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨U, hU, hValue⟩ := Nat.sInf_mem hFinite
    obtain ⟨cs, hs, hOpt⟩ := block_optimum_attained T metric (rowPrefix rows (previous p U))
    have hAdded := optimum_le T metric (add_final_column rows p hbound U hU cs hs)
    rw [append_score, hOpt] at hAdded
    rw [hValue]
    simpa [score] using hAdded
  · calc
      sInf costs ≤ optimum T metric (rowPrefix rows (previous p U)) +
          columnCost T metric (lastColumn rows p U) := Nat.sInf_le ⟨U, hU, rfl⟩
      _ ≤ score T metric cols + columnCost T metric y :=
        Nat.add_le_add (optimum_le T metric hcols) (by rw [hy])
      _ = optimum T metric (rowPrefix rows p) := by
        simpa [append_score, score] using hbest

/-- Theorem 2, cutting a column-additive tree alignment into prescribed row blocks. -/
theorem exact_block_decomposition (blocks : Fin q → Rows k A) :
    cutOptimum T metric blocks = ∑ b, optimum T metric (blocks b) ∧
      ∃ cols, CutAligns blocks cols ∧ score T metric cols = cutOptimum T metric blocks := by
  have hSum (perBlock : Fin q → Alignment k A) :
      score T metric (List.ofFn perBlock).flatten = ∑ b, score T metric (perBlock b) := by
    have all (xs : List (Alignment k A)) :
        score T metric xs.flatten = (xs.map (score T metric)).sum := by
      induction xs with
      | nil => rfl
      | cons a as ih => simp [append_score, ih]
    rw [all, List.map_ofFn, List.sum_ofFn]
    rfl
  choose best hAlign hCost using fun b : Fin q => block_optimum_attained T metric (blocks b)
  let cols := (List.ofFn best).flatten
  have hc : CutAligns blocks cols := ⟨best, rfl, hAlign⟩
  have hl : ∑ b, optimum T metric (blocks b) ≤ cutOptimum T metric blocks := by
    have hh : {n : ℕ | ∃ as, CutAligns blocks as ∧ n = score T metric as}.Nonempty :=
      ⟨score T metric cols, cols, hc, rfl⟩
    obtain ⟨as, ⟨perBlock, rfl, ha⟩, he⟩ := Nat.sInf_mem hh
    rw [cutOptimum, he, hSum]
    exact Finset.sum_le_sum (fun b _ => optimum_le T metric (ha b))
  have hu : cutOptimum T metric blocks ≤ ∑ b, optimum T metric (blocks b) := by
    have hh := Nat.sInf_le (s := {n | ∃ as, CutAligns blocks as ∧ n = score T metric as})
      ⟨cols, hc, rfl⟩
    simpa [cutOptimum, cols, hSum, hCost] using hh
  have hEq := le_antisymm hu hl
  exact ⟨hEq, cols, hc, by simp [cols, hSum, hCost, hEq]⟩

private theorem leaf_label_attainment (y : Column k A) :
    ∃ label : V → Option A, (∀ i, label (T.leaf i) = y i) ∧
      edgeSum T metric label = columnCost T metric y := by
  let seed : V → Option A := fun v => if h : ∃ i, T.leaf i = v then y (Classical.choose h) else none
  have hSeed (i : Fin k) : seed (T.leaf i) = y i := by
    have hi : ∃ j, T.leaf j = T.leaf i := ⟨i, rfl⟩
    rw [show seed (T.leaf i) = y (Classical.choose hi) by simp [seed, hi]]
    exact congrArg y (T.leaf.injective (Classical.choose_spec hi))
  have h : {n | ∃ label : V → Option A,
      (∀ i, label (T.leaf i) = y i) ∧ n = edgeSum T metric label}.Nonempty :=
    ⟨_, seed, hSeed, rfl⟩
  obtain ⟨label, hl, hcost⟩ := Nat.sInf_mem h
  exact ⟨label, hl, hcost.symm⟩

private theorem endpoints_of_zip {vs ws : List V} {u v : V}
    (h : (u, v) ∈ vs.zip ws) : u ∈ vs ∧ v ∈ ws := by
  induction vs generalizing ws with
  | nil => simp at h
  | cons a as ih =>
    cases ws with
    | nil => simp at h
    | cons b bs =>
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · simp
      · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

private theorem path_metric_bound (label : V → Option A) (vertices : List V) (u v : V)
    (h : IsPath T vertices u v) :
    metric.d (label u) (label v) ≤
      ∑ e ∈ T.edges.filter (PathUses vertices), metric.d (label e.1) (label e.2) := by
  induction vertices generalizing u with
  | nil => simp [IsPath] at h
  | cons head tail ih =>
    obtain ⟨hhead, hend, hd, hadj⟩ := h
    have hu : u = head := by simpa [eq_comm] using hhead
    subst u
    cases tail with
    | nil =>
      have hv : head = v := by simpa using hend
      subst v
      simp [(metric.zero_iff (label head) (label head)).mpr rfl]
    | cons next rest =>
      have htail : IsPath T (next :: rest) next v := by
        refine ⟨rfl, by simpa using hend, (List.nodup_cons.mp hd).2, ?_⟩
        intro x y hxy
        exact hadj x y (List.mem_cons_of_mem _ hxy)
      obtain ⟨e, he, hort⟩ : ∃ e ∈ T.edges, e = (head, next) ∨ e = (next, head) := by
        rcases hadj head next (by simp) with hEdge | hEdge
        · exact ⟨(head, next), hEdge, Or.inl rfl⟩
        · exact ⟨(next, head), hEdge, Or.inr rfl⟩
      have hcost : metric.d (label e.1) (label e.2) = metric.d (label head) (label next) := by
        rcases hort with rfl | rfl
        · rfl
        · exact metric.symm _ _
      have hfirst : PathUses (head :: next :: rest) e := ⟨head, next, by simp, hort⟩
      have hnot : e ∉ T.edges.filter (PathUses (next :: rest)) := by
        intro hm
        obtain ⟨x, y, hxy, hxy'⟩ := (Finset.mem_filter.mp hm).2
        have hends := endpoints_of_zip hxy
        have hn := (List.nodup_cons.mp hd).1
        have hmY : y ∈ next :: rest := by simpa using List.mem_cons_of_mem next hends.2
        apply hn
        rcases hort with ho | ho <;> rcases hxy' with hr | hr
        · rw [ho, Prod.mk.injEq] at hr
          simpa [← hr.1] using hends.1
        · rw [ho, Prod.mk.injEq] at hr
          simpa [← hr.1] using hmY
        · rw [ho, Prod.mk.injEq] at hr
          simpa [← hr.2] using hmY
        · rw [ho, Prod.mk.injEq] at hr
          simpa [← hr.2] using hends.1
      have hsub : insert e (T.edges.filter (PathUses (next :: rest))) ⊆
          T.edges.filter (PathUses (head :: next :: rest)) := by
        intro f hf
        rcases Finset.mem_insert.mp hf with rfl | hf
        · exact Finset.mem_filter.mpr ⟨he, hfirst⟩
        · obtain ⟨hfe, x, y, hxy, hor⟩ := Finset.mem_filter.mp hf
          exact Finset.mem_filter.mpr ⟨hfe, x, y, List.mem_cons_of_mem _ hxy, hor⟩
      calc
        metric.d (label head) (label v) ≤
            metric.d (label head) (label next) + metric.d (label next) (label v) :=
          metric.triangle _ _ _
        _ ≤ ∑ f ∈ insert e (T.edges.filter (PathUses (next :: rest))),
            metric.d (label f.1) (label f.2) := by
          rw [Finset.sum_insert hnot, hcost]
          exact Nat.add_le_add_left (ih next htail) _
        _ ≤ _ := Finset.sum_le_sum_of_subset hsub

private theorem packed_column (pairs : Finset (Fin k × Fin k))
    (path : Fin k × Fin k → List V) (weight : Fin k × Fin k → ℝ)
    (hnonneg : ∀ p ∈ pairs, 0 ≤ weight p)
    (hpath : ∀ p ∈ pairs, IsPath T (path p) (T.leaf p.1) (T.leaf p.2))
    (hcapacity : ∀ e ∈ T.edges, (∑ p ∈ edgePairs pairs path e, weight p) ≤ 1)
    (y : Column k A) :
    (∑ p ∈ pairs, weight p * (metric.d (y p.1) (y p.2) : ℝ)) ≤ (columnCost T metric y : ℝ) := by
  obtain ⟨label, hl, hcost⟩ := leaf_label_attainment T metric y
  let c : V × V → ℝ := fun e => metric.d (label e.1) (label e.2)
  have hc (e : V × V) : 0 ≤ c e := Nat.cast_nonneg _
  have htriangle (p : Fin k × Fin k) (hp : p ∈ pairs) :
      (metric.d (y p.1) (y p.2) : ℝ) ≤ ∑ e ∈ T.edges.filter (PathUses (path p)), c e := by
    have hh := path_metric_bound T metric label (path p) _ _ (hpath p hp)
    rw [hl p.1, hl p.2] at hh
    dsimp only [c]
    exact_mod_cast hh
  calc
    _ ≤ ∑ p ∈ pairs, weight p * ∑ e ∈ T.edges.filter (PathUses (path p)), c e :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (htriangle p hp) (hnonneg p hp)
    _ = ∑ e ∈ T.edges, (∑ p ∈ edgePairs pairs path e, weight p) * c e := by
      simp only [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      unfold edgePairs
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hh : PathUses (path p) e <;> simp [hh]
    _ ≤ ∑ e ∈ T.edges, c e := by
      apply Finset.sum_le_sum
      intro e he
      simpa using mul_le_mul_of_nonneg_right (hcapacity e he) (hc e)
    _ = (columnCost T metric y : ℝ) := by
      rw [← hcost, edgeSum, Nat.cast_sum]

private def pairColumn (y : Column k A) (i j : Fin k) : Column 2 A :=
  fun r => if r = 0 then y i else y j

private def pairProjection (cols : Alignment k A) (i j : Fin k) : Alignment 2 A :=
  cols.filterMap fun y => if (y i).isSome || (y j).isSome then some (pairColumn y i j) else none

private theorem pair_projection_aligns (i j : Fin k) (cols : Alignment k A) (rows : Rows k A)
    (h : Aligns rows cols) : Aligns (asPair rows i j) (pairProjection cols i j) := by
  refine ⟨?_, ?_⟩
  · intro col hc
    obtain ⟨y, _, hy⟩ := List.mem_filterMap.mp hc
    by_cases hkeep : (y i).isSome || (y j).isSome
    · simp only [hkeep, ite_true, Option.some.injEq] at hy
      subst col
      have ho : (y i).isSome = true ∨ (y j).isSome = true := by simpa using hkeep
      rcases ho with hleft | hright
      · exact ⟨0, by simp [pairColumn, hleft]⟩
      · exact ⟨1, by simpa [pairColumn] using hright⟩
    · simp [hkeep] at hy
  · have hproj (r : Fin 2) :
        projected (pairProjection cols i j) r =
          if r = 0 then projected cols i else projected cols j := by
      clear h rows
      induction cols with
      | nil => simp [pairProjection, projected]
      | cons y more ih =>
        cases hi : y i <;> cases hj : y j <;> fin_cases r <;>
          simp [pairProjection, projected, hi, hj, pairColumn] at ih ⊢ <;>
          simpa [ih]
    intro r
    rw [hproj, h.2 i, h.2 j]
    rfl

private theorem pair_projection_cost (cols : Alignment k A) (i j : Fin k) :
    score pairGraph metric (pairProjection cols i j) ≤
      (cols.map (fun y => metric.d (y i) (y j))).sum := by
  induction cols with
  | nil => rfl
  | cons y cols ih =>
    have hcol : columnCost pairGraph metric (pairColumn y i j) ≤ metric.d (y i) (y j) := by
      apply Nat.sInf_le
      refine ⟨pairColumn y i j, fun r => rfl, ?_⟩
      simp [edgeSum, pairGraph, pairColumn]
    have hscore : score pairGraph metric (pairColumn y i j :: pairProjection cols i j) =
        columnCost pairGraph metric (pairColumn y i j) + score pairGraph metric (pairProjection cols i j) := rfl
    have hstep : pairProjection (y :: cols) i j =
        if (y i).isSome || (y j).isSome then pairColumn y i j :: pairProjection cols i j
        else pairProjection cols i j := by
      unfold pairProjection
      rw [List.filterMap_cons]
      by_cases hkeep : (y i).isSome || (y j).isSome
      · simp only [if_pos hkeep]
      · simp only [if_neg hkeep]
    rw [hstep, List.map_cons, List.sum_cons]
    split
    · rw [hscore]
      exact Nat.add_le_add hcol ih
    · exact ih.trans (Nat.le_add_left _ _)

private theorem pair_block_bound (cols : Alignment k A) (rows : Rows k A)
    (h : Aligns rows cols) (i j : Fin k) :
    pairDistance metric (rows i) (rows j) ≤ (cols.map (fun y => metric.d (y i) (y j))).sum :=
  (optimum_le pairGraph metric (pair_projection_aligns i j cols rows h)).trans
    (pair_projection_cost metric cols i j)

private theorem packed_block (pairs : Finset (Fin k × Fin k))
    (path : Fin k × Fin k → List V) (weight : Fin k × Fin k → ℝ)
    (hnonneg : ∀ p ∈ pairs, 0 ≤ weight p)
    (hpath : ∀ p ∈ pairs, IsPath T (path p) (T.leaf p.1) (T.leaf p.2))
    (hcapacity : ∀ e ∈ T.edges, (∑ p ∈ edgePairs pairs path e, weight p) ≤ 1)
    (cols : Alignment k A) :
    (∑ p ∈ pairs, weight p * ((cols.map (fun y => metric.d (y p.1) (y p.2))).sum : ℝ)) ≤
      (score T metric cols : ℝ) := by
  induction cols with
  | nil => simp [score]
  | cons y cols ih =>
    have hy := packed_column T metric pairs path weight hnonneg hpath hcapacity y
    simp only [score, List.map_cons, List.sum_cons, Nat.cast_add, mul_add, Finset.sum_add_distrib] at ih ⊢
    exact add_le_add hy ih

/-- Proposition 3, the fractional packing lower bound for leaf paths. -/
theorem pair_packing_bound (blocks : Fin q → Rows k A) (pairs : Finset (Fin k × Fin k))
    (path : Fin k × Fin k → List V) (weight : Fin k × Fin k → ℝ)
    (hordered : ∀ p ∈ pairs, p.1 < p.2)
    (hnonneg : ∀ p ∈ pairs, 0 ≤ weight p)
    (hpath : ∀ p ∈ pairs, IsPath T (path p) (T.leaf p.1) (T.leaf p.2))
    (hcapacity : ∀ e ∈ T.edges,
      (∑ p ∈ edgePairs pairs path e, weight p) ≤ 1) :
    (∑ p ∈ pairs, weight p * ∑ b,
      (pairDistance metric (blocks b p.1) (blocks b p.2) : ℝ)) ≤
      (cutOptimum T metric blocks : ℝ) := by
  choose cols hcols hs using fun b : Fin q => block_optimum_attained T metric (blocks b)
  have hblock (b : Fin q) : (∑ p ∈ pairs, weight p *
        (pairDistance metric (blocks b p.1) (blocks b p.2) : ℝ)) ≤
      (optimum T metric (blocks b) : ℝ) := by
    rw [← hs b]
    apply le_trans _ (packed_block T metric pairs path weight hnonneg hpath hcapacity (cols b))
    apply Finset.sum_le_sum
    intro p hp
    apply mul_le_mul_of_nonneg_left _ (hnonneg p hp)
    exact_mod_cast pair_block_bound metric (cols b) (blocks b) (hcols b) p.1 p.2
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, (exact_block_decomposition T metric blocks).1, Nat.cast_sum]
  exact Finset.sum_le_sum fun b _ => hblock b

/-- Theorem 4, pruning and the strict descent certificate for arbitrary neighborhoods. -/
theorem descent_stopping {I : Type*} (tree : I → LeafGraph k V)
    (blocks : Fin q → Rows k A) (neighbor : I → I → Prop)
    (bound : I → ℕ) (start : I) (moves : List I) (last : I)
    (hbound : ∀ candidate, bound candidate ≤ cutOptimum (tree candidate) metric blocks)
    (hwalk : IsDescentWalk (fun c => cutOptimum (tree c) metric blocks) neighbor start moves)
    (hlast : (start :: moves).getLast? = some last)
    (hstopped : ∀ candidate, neighbor last candidate →
      bound candidate < cutOptimum (tree last) metric blocks →
      cutOptimum (tree last) metric blocks ≤ cutOptimum (tree candidate) metric blocks) :
    moves.length ≤ cutOptimum (tree start) metric blocks ∧
      (∃ cols, CutAligns blocks cols ∧
        score (tree last) metric cols = cutOptimum (tree last) metric blocks) ∧
      ∀ candidate, neighbor last candidate →
        cutOptimum (tree last) metric blocks ≤ cutOptimum (tree candidate) metric blocks := by
  let value := fun c => cutOptimum (tree c) metric blocks
  have hLength (s : I) (walk : List I) (hw : IsDescentWalk value neighbor s walk) :
      walk.length ≤ value s := by
    induction walk generalizing s with
    | nil => simp
    | cons next rest ih =>
      have hStep := hw s next (by simp)
      have hRest : IsDescentWalk value neighbor next rest := by
        intro u v huv
        exact hw u v (by simp [huv])
      have hRec := ih next hRest
      simp only [List.length_cons]
      omega
  refine ⟨hLength start moves hwalk, (exact_block_decomposition (tree last) metric blocks).2, ?_⟩
  intro candidate hn
  by_cases h : bound candidate < value last
  · exact hstopped candidate hn h
  · exact (Nat.le_of_not_gt h).trans (hbound candidate)

/-- Example 5, feasibility and distinctness of the displayed quartet alignments. -/
theorem quartet_alignments :
    CutAligns toyBlocks toyStartAlignment ∧ CutAligns toyBlocks toyMovedAlignment ∧
      toyStartAlignment ≠ toyMovedAlignment := by
  let first : Alignment 4 Toy := [![some a, none, some a, none]]
  let middle : Alignment 4 Toy := [![some b, some b, some b, some b]]
  let startLast : Alignment 4 Toy :=
    [![some a, some a, some a, some a], ![none, some a, none, some b]]
  let movedLast : Alignment 4 Toy :=
    [![none, some a, none, some a], ![some a, some a, some a, some b]]
  have valid (last : Alignment 4 Toy) (hLast : Aligns (toyBlocks 2) last) :
      ∀ i, Aligns (toyBlocks i) (![first, middle, last] i) := by
    intro i
    fin_cases i
    · change Aligns (toyBlocks 0) first
      refine ⟨?_, ?_⟩
      · intro col hm
        simp [first] at hm
        subst col
        exact ⟨0, rfl⟩
      · intro j
        fin_cases j <;> rfl
    · change Aligns (toyBlocks 1) middle
      refine ⟨?_, ?_⟩
      · intro col hm
        simp [middle] at hm
        subst col
        exact ⟨0, rfl⟩
      · intro j
        fin_cases j <;> rfl
    · exact hLast
  have hStart : Aligns (toyBlocks 2) startLast := by
    refine ⟨?_, ?_⟩
    · intro col hm
      simp [startLast] at hm
      rcases hm with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · intro j
      fin_cases j <;> rfl
  have hMoved : Aligns (toyBlocks 2) movedLast := by
    refine ⟨?_, ?_⟩
    · intro col hm
      simp [movedLast] at hm
      rcases hm with rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    · intro j
      fin_cases j <;> rfl
  refine ⟨⟨![first, middle, startLast], rfl, valid _ hStart⟩,
    ⟨![first, middle, movedLast], rfl, valid _ hMoved⟩, ?_⟩
  intro he
  have h := congrArg (fun (cols : Alignment 4 Toy) =>
    cols[2]?.bind (fun col => col 0)) he
  change some Toy.a = none at h
  cases h

end CutTreeAlignmentChallenge
