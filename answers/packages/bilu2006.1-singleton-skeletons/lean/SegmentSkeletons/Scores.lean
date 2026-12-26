import SegmentSkeletons.Model

namespace SegmentSkeletons

open Finset
open scoped BigOperators

private theorem mem_words {n m : ℕ} (A : Alignment n) : A ∈ words m ↔ A.length ≤ m := by
  induction m generalizing A with
  | zero => simp [words]
  | succ m ih =>
    cases A with
    | nil => simp [words]
    | cons C A =>
      constructor
      · intro inWords
        simp only [words, mem_insert, List.cons_ne_nil, false_or, mem_biUnion, mem_univ,
          true_and, mem_image, List.cons.injEq] at inWords
        obtain ⟨D,B,hB,hDC,hBA⟩ := inWords
        subst B
        simpa using (ih A).mp hB
      · intro length
        apply mem_insert_of_mem
        exact mem_biUnion.mpr ⟨C,mem_univ _,mem_image.mpr ⟨A,(ih A).mpr (by simpa using length),rfl⟩⟩

private theorem column_has_length {n k : ℕ} (I : Instance n k) (valid : I.valid)
    {F : Finset (Pair n)} {C : Column n} (legal : legalColumn I F C) :
    ∃ u ∈ C, ∀ v ∈ C, I.length v = I.length u := by
  obtain ⟨u,hu⟩ := legal.1
  refine ⟨u,hu,fun v hv => ?_⟩
  by_cases close : u = v
  · simp [close]
  · have eq := (valid.2.2.2 _ ((mem_sdiff.mp (legal.2 u hu v hv close)).1)).2.1
    rcases le_total u v with uv | vu
    · simpa [orderedPair, min_eq_left uv, max_eq_right uv] using eq.symm
    · simpa [orderedPair, min_eq_right vu, max_eq_left vu] using eq

private theorem column_class {n k : ℕ} (I : Instance n k) (valid : I.valid)
    {F : Finset (Pair n)} {C : Column n} (legal : legalColumn I F C) :
    (C ⊆ long I ∧ Disjoint C (short I)) ∨ (C ⊆ short I ∧ Disjoint C (long I)) := by
  obtain ⟨u,_,lengths⟩ := column_has_length I valid legal
  by_cases singleton : I.length u = 1
  · right
    refine ⟨fun v hv => by simp [short, lengths v hv, singleton], disjoint_left.mpr ?_⟩
    intro v hv longv
    simp [long, lengths v hv, singleton] at longv
  · left
    have large : 1 < I.length u := by have p := valid.2.2.1 u; omega
    refine ⟨fun v hv => by simp [long, lengths v hv, large], disjoint_left.mpr ?_⟩
    intro v hv shortv
    simp [short, lengths v hv, singleton] at shortv

private theorem filter_row {n : ℕ} (S : Column n) (row : List (Segment n)) (A : Alignment n)
    (split : ∀ C ∈ A, C ⊆ S ∨ Disjoint C S) :
    (A.filter (fun C => decide (C ⊆ S))).flatMap (fun C => C.toList.filter (fun u => decide (u ∈ row))) =
      (A.flatMap (fun C => C.toList.filter (fun u => decide (u ∈ row)))).filter
        (fun u => decide (u ∈ S)) := by
  induction A with
  | nil => simp
  | cons C A ih =>
    have sub : ∀ D ∈ A, D ⊆ S ∨ Disjoint D S := fun D hD => split D (List.mem_cons_of_mem _ hD)
    let useRow := C.toList.filter (fun u => decide (u ∈ row))
    have underlying : ∀ u ∈ useRow, u ∈ C := fun u hu => mem_toList.mp (List.mem_filter.mp hu).1
    by_cases here : C ⊆ S
    · have keep : useRow.filter (fun u => decide (u ∈ S)) = useRow := by
        apply List.filter_eq_self.mpr
        intro u hu
        exact decide_eq_true (here (underlying u hu))
      have cons : (C :: A).filter (fun D => decide (D ⊆ S)) =
          C :: A.filter (fun D => decide (D ⊆ S)) := by simp [here]
      rw [cons, List.flatMap_cons, List.flatMap_cons, List.filter_append]
      change useRow ++ (A.filter _).flatMap _ = useRow.filter _ ++ (A.flatMap _).filter _
      rw [keep, ih sub]
    · have disj := (split C (by simp)).resolve_left here
      have skip : useRow.filter (fun u => decide (u ∈ S)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro u hu
        simpa using (disjoint_left.mp disj (underlying u hu))
      have cons : (C :: A).filter (fun D => decide (D ⊆ S)) =
          A.filter (fun D => decide (D ⊆ S)) := by simp [here]
      rw [cons, List.flatMap_cons, List.filter_append]
      change (A.filter _).flatMap _ = useRow.filter _ ++ (A.flatMap _).filter _
      rw [skip, List.nil_append, ih sub]

private def classProject {n : ℕ} (T : Column n) (A : Alignment n) : Alignment n :=
  A.filter fun C => decide (C ⊆ T)

private theorem class_legal {n k : ℕ} (I : Instance n k) {T : Column n}
    {F : Finset (Pair n)} {A : Alignment n}
    (hA : feasible I univ F A) (split : ∀ C ∈ A, C ⊆ T ∨ Disjoint C T) :
    feasible I T F (classProject T A) := by
  constructor
  · intro C hC
    obtain ⟨mem, sub⟩ := List.mem_filter.mp hC
    exact ⟨of_decide_eq_true sub, (hA.1 C mem).2⟩
  · intro i
    unfold classProject
    rw [filter_row T (I.row i) A split, hA.2 i]
    simp

private theorem score_classes {n k : ℕ} (I : Instance n k) (A : Alignment n)
    (part : ∀ C ∈ A, (C ⊆ long I ∧ ¬ C ⊆ short I) ∨ (C ⊆ short I ∧ ¬ C ⊆ long I)) :
    score I A = score I (classProject (long I) A) + score I (classProject (short I) A) := by
  induction A with
  | nil => simp [score,classProject]
  | cons C A ih =>
    have tail := ih (fun D hD => part D (List.mem_cons_of_mem _ hD))
    rcases part C (by simp) with ⟨h₁,h₂⟩ | ⟨h₂,h₁⟩
    · simp [score, classProject, h₁, h₂] at tail ⊢
      linarith
    · simp [score, classProject, h₁, h₂] at tail ⊢
      linarith

private theorem disjoint_not_subset {n : ℕ} {C T : Column n} (nonempty : C.Nonempty)
    (apart : Disjoint C T) : ¬ C ⊆ T := by
  intro sub
  obtain ⟨u,hu⟩ := nonempty
  exact (disjoint_left.mp apart hu) (sub hu)

/-- Independent long and short optima bound every feasible full alignment. -/
theorem sum_of_class_optima_bound {n k : ℕ} (I : Instance n k) (hI : I.valid)
    (F : Finset (Pair n)) :
    optimum I univ F ≤ classBound I F := by
  classical
  unfold optimum
  apply Finset.sup_le_iff.mpr
  intro A inSet
  obtain ⟨inWords,hA⟩ := mem_filter.mp inSet
  have split (C : Column n) (mem : C ∈ A) := column_class I hI (hA.1 C mem).2
  have longLegal := class_legal I hA (T := long I)
    (fun C mem => (split C mem).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2))
  have shortLegal := class_legal I hA (T := short I)
    (fun C mem => (split C mem).elim (fun h => Or.inr h.2) (fun h => Or.inl h.1))
  have bounded (T : Column n) : classProject T A ∈ words n :=
    (mem_words _).mpr ((List.length_filter_le _ _).trans ((mem_words _).mp inWords))
  have below (T : Column n) (legal : feasible I T F (classProject T A)) :
      (score I (classProject T A) : Value) ≤ optimum I T F :=
    le_sup (f := fun A => (score I A : Value)) (mem_filter.mpr ⟨bounded T,legal⟩)
  rw [score_classes I A (fun C mem => (split C mem).imp
    (fun h => ⟨h.1, disjoint_not_subset (hA.1 C mem).2.1 h.2⟩)
    (fun h => ⟨h.1, disjoint_not_subset (hA.1 C mem).2.1 h.2⟩))]
  exact add_le_add (below (long I) longLegal) (below (short I) shortLegal)

private theorem occurrences_card {n k : ℕ} (I : Instance n k) (valid : I.valid) {T : Column n}
    {F : Finset (Pair n)} {A : Alignment n} (legal : feasible I T F A) :
    (A.flatMap Finset.toList).length = T.card := by
  classical
  let occurrences := A.flatMap Finset.toList
  have filtered (i : Fin k) : (occurrences.filter fun v => decide (v ∈ I.row i)) =
      (I.row i).filter (fun u => decide (u ∈ T)) := by
    unfold occurrences
    rw [List.filter_flatMap, legal.2 i]
  have once : occurrences.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro u
    obtain ⟨i, hi, _⟩ := valid.2.1 u
    rw [← List.count_filter (p := fun v => decide (v ∈ I.row i)) (decide_eq_true hi), filtered]
    exact (List.nodup_iff_count_le_one.mp ((valid.1 i).filter _)) u
  have all : occurrences.toFinset = T := by
    ext u
    constructor
    · intro hu
      obtain ⟨C,hC,present⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hu)
      exact (legal.1 C hC).1 (mem_toList.mp present)
    · intro hu
      obtain ⟨i, hi, _⟩ := valid.2.1 u
      have row : u ∈ (I.row i).filter (fun v => decide (v ∈ T)) := by simp [hi,hu]
      rw [← filtered i] at row
      exact List.mem_toFinset.mpr (List.mem_filter.mp row).1
  rw [← all, List.toFinset_card_of_nodup once]

private theorem length_le_segments {n k : ℕ} (I : Instance n k) (valid : I.valid)
    {F : Finset (Pair n)} {A : Alignment n} (legal : feasible I univ F A) :
    A.length ≤ n := by
  have nonempty_cols (B : Alignment n) (every : ∀ C ∈ B, C.Nonempty) :
      B.length ≤ (B.flatMap Finset.toList).length := by
    induction B with
    | nil => simp
    | cons C B ih =>
      have c := card_pos.mpr (every C (by simp))
      have b := ih (fun D hD => every D (List.mem_cons_of_mem _ hD))
      rw [List.flatMap_cons, List.length_append, List.length_cons, Finset.length_toList]
      omega
  have lengths := occurrences_card I valid legal
  have bound := nonempty_cols A (fun C hc => (legal.1 C hc).2.1)
  rw [lengths] at bound
  simpa using bound

/-- In the uniform objective the singleton score is occurrence count minus column count. -/
theorem singleton_column_count {n k : ℕ} (I : Instance n k) (hI : I.valid)
    (uniform : I.reward = uniformReward I)
    (F : Finset (Pair n)) (S : Alignment n) (hS : feasible I (short I) F S) :
    score I S = ((short I).card : ℤ) - S.length := by
  have single_reward (C : Column n) (inside : C ⊆ short I) (nonempty : C.Nonempty) :
      I.reward C = (C.card : ℤ) - 1 := by
    rw [uniform, uniformReward]
    cases ac : C.toList with
    | nil =>
      have cc := Finset.length_toList C
      rw [ac] at cc
      have pos := card_pos.mpr nonempty
      simp at cc
      omega
    | cons u us =>
      have belongs : u ∈ C := by rw [← mem_toList, ac]; simp
      have len : I.length u = 1 := by simpa [short] using inside belongs
      have pos := card_pos.mpr nonempty
      simp [len]
      omega
  have count (A : Alignment n) (legal : ∀ C ∈ A, C ⊆ short I ∧ C.Nonempty) :
      score I A = ((A.flatMap Finset.toList).length : ℤ) - A.length := by
    induction A with
    | nil => simp [score]
    | cons C A ih =>
      have hC := legal C (by simp)
      have rest := ih (fun D hD => legal D (List.mem_cons_of_mem _ hD))
      change I.reward C + score I A = _
      rw [single_reward C hC.1 hC.2, rest, List.flatMap_cons, List.length_append,
        List.length_cons, Finset.length_toList]
      omega
  rw [count S (fun C hc => ⟨(hS.1 C hc).1, (hS.1 C hc).2.1⟩), occurrences_card I hI hS]

/-- A feasible merge of class optima attains the full optimum and its upper bound. -/
theorem compatible_class_optima_exact {n k : ℕ} (I : Instance n k) (hI : I.valid)
    (F : Finset (Pair n)) (L S A : Alignment n)
    (_legalL : feasible I (long I) F L) (_legalS : feasible I (short I) F S)
    (legalA : feasible I univ F A) (sameColumns : A.Perm (L ++ S))
    (maxL : (score I L : Value) = optimum I (long I) F)
    (maxS : (score I S : Value) = optimum I (short I) F) :
    (score I A : Value) = optimum I univ F ∧ optimum I univ F = classBound I F := by
  classical
  have scoreMerge : score I A = score I L + score I S := by
    have eq := (sameColumns.map I.reward).sum_eq
    simpa [score, List.sum_append] using eq
  have hits : (score I A : Value) = classBound I F := by
    rw [scoreMerge, classBound, ← maxL, ← maxS]
    rfl
  have lower : (score I A : Value) ≤ optimum I univ F :=
    le_sup (f := fun A => (score I A : Value)) (mem_filter.mpr ⟨(mem_words _).mpr (length_le_segments I hI legalA),legalA⟩)
  have upper := sum_of_class_optima_bound I hI F
  have equal := le_antisymm upper (hits ▸ lower)
  exact ⟨hits.trans equal.symm, equal⟩

/-- Restricting and concatenating feasible regional choices gives the sum of local optima. -/
theorem region_optimum_from_projections {ι G : Type*} [Fintype ι] {L : ι → Type*}
    (global : Finset G) (localChoices : (i : ι) → Finset (L i))
    (globalScore : G → ℤ) (localScore : (i : ι) → L i → ℤ)
    (localNonempty : ∀ i, (localChoices i).Nonempty)
    (restrict : ∀ g ∈ global, ∃ x : (i : ι) → L i,
      (∀ i, x i ∈ localChoices i) ∧ globalScore g = ∑ i, localScore i (x i))
    (concatenate : ∀ x : (i : ι) → L i, (∀ i, x i ∈ localChoices i) →
      ∃ g ∈ global, globalScore g = ∑ i, localScore i (x i)) :
    ∃ g ∈ global, (∀ other ∈ global, globalScore other ≤ globalScore g) ∧
      ∃ best : (i : ι) → L i,
        (∀ i, best i ∈ localChoices i ∧
          ∀ choice ∈ localChoices i, localScore i choice ≤ localScore i (best i)) ∧
        globalScore g = ∑ i, localScore i (best i) := by
  classical
  choose best hmem optimum using fun i => exists_max_image (localChoices i) (localScore i) (localNonempty i)
  obtain ⟨g, hg, hscore⟩ := concatenate best hmem
  refine ⟨g, hg, ?_, best, fun i => ⟨hmem i, optimum i⟩, hscore⟩
  intro other hother
  obtain ⟨x, hx, scorex⟩ := restrict other hother
  rw [scorex, hscore]
  exact sum_le_sum fun i _ => optimum i (x i) (hx i)

end SegmentSkeletons
