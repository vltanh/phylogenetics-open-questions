module

public import NelpRecognition.Defs

@[expose] public section

namespace NelpRecognition

open scoped BigOperators

theorem vertex_count (n : ℕ) : Fintype.card (Vertex n) = 2 * n + 3 := by
  simp only [Vertex, Fintype.card_sum, Fintype.card_fin]
  omega

theorem spine_has_two_children {n : ℕ} (i : Fin (n + 1)) :
    (children (.inl i : Vertex n)).card = 2 := by
  by_cases h : i.val < n
  · simp [children, h]
  · have hne : (⟨n, by omega⟩ : Fin (n + 2)) ≠ ⟨n + 1, by omega⟩ := by
      intro he
      have hv : n = n+1 := congrArg Fin.val he
      omega
    simp [children, h, hne]

theorem leaf_has_no_children {n : ℕ} (i : Fin (n + 2)) :
    children (.inr i : Vertex n) = ∅ := rfl

theorem child_rank_increases {n : ℕ} {u v : Vertex n} (h : v ∈ children u) :
    rank u < rank v := by
  cases u with
  | inr i => simp [children] at h
  | inl i =>
    by_cases hi : i.val < n
    · simp [children, hi] at h
      rcases h with rfl | rfl <;> simp [rank] <;> omega
    · simp [children, hi] at h
      rcases h with rfl | rfl <;> simp [rank] <;> omega

theorem parent_none_iff_root {n : ℕ} (v : Vertex n) :
    parent v = none ↔ v = root n := by
  cases v with
  | inr j => constructor <;> intro h <;> cases h
  | inl i =>
    constructor
    · intro h
      have hz : i.val=0 := by
        by_contra hz
        simp only [parent,dif_neg hz,Option.some_ne_none] at h
      exact congrArg Sum.inl (Fin.ext hz)
    · intro h
      have hi : i=⟨0,by omega⟩ := Sum.inl.inj h
      subst i
      simp [parent]

theorem children_iff_parent {n : ℕ} (u v : Vertex n) :
    v ∈ children u ↔ parent v = some u := by
  cases u with
  | inr i =>
    cases v with
    | inr j => simp only [children,Finset.notMem_empty,parent,Option.some.injEq,Sum.inl_ne_inr]
    | inl j =>
      by_cases hj : j.val=0 <;>
        simp only [children,Finset.notMem_empty,parent,hj,↓reduceDIte,reduceCtorEq,Option.some.injEq,Sum.inl_ne_inr]
  | inl i =>
    cases v with
    | inl j =>
      by_cases hi : i.val<n <;> by_cases hj : j.val=0 <;>
        simp only [children,parent,hi,hj,↓reduceDIte,Finset.mem_insert,Finset.mem_singleton,
          Sum.inl.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,reduceCtorEq,Option.some.injEq,
          Fin.ext_iff,Fin.val_mk,false_or,or_false] <;>
        (have ii := i.isLt
         have jj := j.isLt
         have hsub : (j.val-1 : Nat)<n :=
           (Nat.sub_lt (Nat.pos_of_ne_zero hj) (by decide : 0<1)).trans_le (Nat.le_of_lt_succ jj)
         change _ ↔ ((j.val-1 : Nat)=i.val)
         constructor <;> intro h <;> first | contradiction | omega)
    | inr j =>
      by_cases hi : i.val<n <;>
        simp only [children,parent,hi,↓reduceDIte,Finset.mem_insert,Finset.mem_singleton,
          Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,Option.some.injEq,
          Sum.inl.injEq,Fin.ext_iff,Fin.val_mk,false_or,or_false] <;>
        have ii := i.isLt <;> have jj := j.isLt <;> omega

theorem terminal_path_length {n : ℕ} (a : Fin n → ℕ) (s : Finset (Fin n)) :
    pathLength a (terminalPath s) = n + 1 + subsetWeight a s := by
  simp [pathLength, terminalPath, edgeCount, depth, root, terminal]

theorem weightedPath_ext {n : ℕ} {p q : WeightedPath n}
    (hs : p.source = q.source) (ht : p.target = q.target)
    (hc : p.selected = q.selected) : p = q := by
  cases p
  cases q
  cases hs
  cases ht
  cases hc
  rfl

/-- Exact finite reduction, including all possible endpoints. -/
theorem nelp_iff_subsetWeight_injective {n : ℕ} (a : Fin n → ℕ) :
    NELP a ↔ Function.Injective (subsetWeight a) := by
  constructor
  · intro h s t hst
    have hp : terminalPath s = terminalPath t :=
      h _ _ rfl rfl (by simpa [terminal_path_length] using congrArg (fun z => n + 1 + z) hst)
    exact congrArg WeightedPath.selected hp
  · intro h p q hs ht hlen
    apply weightedPath_ext hs ht
    apply h
    unfold pathLength at hlen
    rw [hs, ht] at hlen
    exact Nat.add_left_cancel hlen

theorem not_nelp_iff_subsetCollision {n : ℕ} (a : Fin n → ℕ) :
    ¬NELP a ↔ SubsetCollision a := by
  rw [nelp_iff_subsetWeight_injective]
  classical
  constructor
  · intro h
    change ¬(∀ s t, subsetWeight a s = subsetWeight a t → s = t) at h
    push_neg at h
    obtain ⟨s, t, heq, hne⟩ := h
    exact ⟨s, t, hne, heq⟩
  · rintro ⟨s, t, hne, heq⟩ hinj
    exact hne (hinj heq)

theorem subsetWeight_pos_iff {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 0 < a i)
    (s : Finset (Fin n)) : 0 < subsetWeight a s ↔ s.Nonempty := by
  unfold subsetWeight
  rw [Finset.sum_pos_iff]
  constructor
  · rintro ⟨i, hi, _⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, hi, ha i⟩

theorem subsetWeight_zero_iff {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 0 < a i)
    (s : Finset (Fin n)) : subsetWeight a s = 0 ↔ s = ∅ := by
  constructor
  · intro h
    by_contra hs
    have hp := (subsetWeight_pos_iff a ha s).mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    omega
  · rintro rfl
    simp [subsetWeight]

theorem collision_iff_equalSubsetSum {n : ℕ} (a : Fin n → ℕ)
    (ha : ∀ i, 0 < a i) : SubsetCollision a ↔ EqualSubsetSum a := by
  constructor
  · rintro ⟨s, t, hne, heq⟩
    have heq' : subsetWeight a (s \ t) = subsetWeight a (t \ s) :=
      Finset.sum_sdiff_eq_sum_sdiff_iff.mpr heq
    have hs : (s \ t).Nonempty := by
      by_contra h
      have hst : s \ t = ∅ := by simpa using h
      have hts : t \ s = ∅ := (subsetWeight_zero_iff a ha _).mp (by simpa [hst, subsetWeight] using heq'.symm)
      exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hst)
        (Finset.sdiff_eq_empty_iff_subset.mp hts))
    have ht : (t \ s).Nonempty := by
      apply (subsetWeight_pos_iff a ha _).mp
      rw [← heq']
      exact (subsetWeight_pos_iff a ha _).mpr hs
    refine ⟨s \ t, t \ s, hs, ht, ?_, heq'⟩
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  · rintro ⟨s, t, hs, ht, hd, heq⟩
    refine ⟨s, t, ?_, heq⟩
    intro hst
    obtain ⟨i, hi⟩ := hs
    exact Finset.disjoint_left.mp hd hi (hst ▸ hi)

/-- The published positive Equal-Subset-Sum problem is precisely non-NELP on
    these funnel-free networks with a rooted binary caterpillar topology. -/
theorem not_nelp_iff_equalSubsetSum {n : ℕ} (a : Fin n → ℕ)
    (ha : ∀ i, 0 < a i) : ¬NELP a ↔ EqualSubsetSum a := by
  rw [not_nelp_iff_subsetCollision, collision_iff_equalSubsetSum a ha]

/-- A fast necessary arithmetic certificate: 2^n different subset sums must fit
    into the integer interval from zero to the total increment. -/
theorem nelp_total_increment_bound {n : ℕ} (a : Fin n → ℕ) (h : NELP a) :
    2 ^ n ≤ (∑ i, a i) + 1 := by
  have hbound (s : Finset (Fin n)) : subsetWeight a s ≤ ∑ i, a i := by
    simpa [subsetWeight] using
      (Finset.sum_le_sum_of_subset (f := a) (Finset.subset_univ s))
  let f : Finset (Fin n) → Fin ((∑ i, a i) + 1) :=
    fun s => ⟨subsetWeight a s, by have := hbound s; omega⟩
  have hf : Function.Injective f := by
    intro s t hst
    apply (nelp_iff_subsetWeight_injective a).mp h
    exact congrArg Fin.val hst
  have hc := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_finset] using hc

end NelpRecognition
