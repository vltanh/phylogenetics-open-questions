module

public import ColumnReliability.Defs

public section

open scoped BigOperators Classical

namespace ColumnReliability

variable {rows n : ℕ} {length : Fin rows → ℕ}

private noncomputable def columnKey (selected : Fin n → Slot length) (P : Partition n)
    (s : Slot length) : ℕ :=
  if h : ∃ i, (selected i).1 = s.1 then
    let i := Classical.choose h
    let total := ∑ r, length r
    if s.2.val < (selected i).2.val then s.2.val else
      if s.2.val = (selected i).2.val then total + (P.val i).val else total + n + s.2.val
  else s.2.val

private theorem columnKey_row (selected : Fin n → Slot length) (P : Partition n) (r : Fin rows) :
    StrictMono (fun j : Fin (length r) => columnKey selected P ⟨r, j⟩) := by
  classical
  intro i j hij
  change (i : ℕ) < (j : ℕ) at hij
  have hi : (i : ℕ) < ∑ r, length r := i.isLt.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
  have hj : (j : ℕ) < ∑ r, length r := j.isLt.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
  by_cases h : ∃ u, (selected u).1 = r
  · simp only [columnKey, dite_eq_left h]
    have hm := (P.val (Classical.choose h)).isLt
    split_ifs <;> omega
  · simpa only [columnKey, dite_eq_right h] using hij

private theorem columnKey_selected (selected : Fin n → Slot length) (P : Partition n)
    (hrows : Function.Injective (fun i => (selected i).1)) (i : Fin n) :
    columnKey selected P (selected i) = (∑ r, length r) + (P.val i).val := by
  classical
  have hi : ∃ u, (selected u).1 = (selected i).1 := ⟨i, rfl⟩
  have hchoose : Classical.choose hi = i := hrows (Classical.choose_spec hi)
  rw [columnKey, dite_eq_left hi, hchoose]
  simp

/-- Any partition of positions in distinct rows lifts to an order-preserving alignment. -/
theorem lifts_partition (selected : Fin n → Slot length)
    (hrows : Function.Injective (fun i => (selected i).1)) (P : Partition n) :
    ∃ A : Alignment length, Projects selected A P := by
  classical
  let key := columnKey selected P
  let keys := (Finset.univ : Finset (Slot length)).image key
  have hcard : keys.card ≤ ∑ r, length r := by
    exact Finset.card_image_le.trans_eq (by simp [Fintype.card_sigma])
  let rank (s : Slot length) : Fin keys.card :=
    (keys.orderIsoOfFin rfl).symm ⟨key s, Finset.mem_image_of_mem key (Finset.mem_univ s)⟩
  let col (s : Slot length) := Fin.castLE hcard (rank s)
  refine ⟨⟨col, ?_⟩, ?_⟩
  · intro r i j hij
    have hk := columnKey_row selected P r hij
    have hr : rank ⟨r, i⟩ < rank ⟨r, j⟩ := (keys.orderIsoOfFin rfl).symm.strictMono hk
    exact hr
  · intro i j
    have hc (x y : Slot length) : col x = col y ↔ key x = key y := by
      simp only [col, Fin.castLE_inj, rank, OrderIso.apply_eq_iff_eq, Subtype.mk.injEq]
    change col (selected i) = col (selected j) ↔ P.val i = P.val j
    rw [hc]
    simp only [key, columnKey_selected selected P hrows, Nat.add_left_cancel_iff]
    exact ⟨Fin.ext, congrArg Fin.val⟩

noncomputable def fiberPartition {β : Type} (f : Fin n → β) : Partition n := by
  classical
  let fibers (i : Fin n) := Finset.univ.filter (fun j => f j = f i)
  have nonempty (i : Fin n) : (fibers i).Nonempty := ⟨i, by simp [fibers]⟩
  let label (i : Fin n) := (fibers i).min' (nonempty i)
  have labeled (i : Fin n) : f (label i) = f i := by
    have h := Finset.min'_mem (fibers i) (nonempty i)
    simpa [label, fibers] using h
  refine ⟨label, fun i => ⟨Finset.min'_le _ _ (by simp [fibers]), ?_⟩⟩
  have h : fibers (label i) = fibers i := by ext j; simp [fibers, labeled]
  unfold label
  congr 1

theorem fiberPartition_iff {β : Type} (f : Fin n → β) (i j : Fin n) :
    (fiberPartition f).val i = (fiberPartition f).val j ↔ f i = f j := by
  classical
  let fibers (i : Fin n) := Finset.univ.filter (fun j => f j = f i)
  have nonempty (i : Fin n) : (fibers i).Nonempty := ⟨i, by simp [fibers]⟩
  have hlabel (i : Fin n) : f ((fiberPartition f).val i) = f i := by
    have h := Finset.min'_mem (fibers i) (nonempty i)
    simpa [fiberPartition, fibers] using h
  constructor
  · intro h
    rw [← hlabel i, ← hlabel j, h]
  · intro h
    change (fibers i).min' (nonempty i) = (fibers j).min' (nonempty j)
    have hf : fibers i = fibers j := by ext k; simp [fibers, h]
    congr 1

noncomputable def pushLaw {α β : Type} [Fintype α] [Fintype β] (f : α → β)
    (q : Law α) : Law β := by
  classical
  refine ⟨fun b => ∑ a, if f a = b then q.weight a else 0, ?_, ?_⟩
  · intro b
    apply Finset.sum_nonneg
    intro a _
    split_ifs
    · exact q.nonneg a
    · exact le_rfl
  · rw [Finset.sum_comm, ← q.total]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single (f a)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp

theorem expect_pushLaw {α β : Type} [Fintype α] [Fintype β] (f : α → β)
    (q : Law α) (g : β → ℝ) : expectation (pushLaw f q) g = expectation q (g ∘ f) := by
  classical
  simp only [expectation, pushLaw, Finset.sum_mul, ite_mul, zero_mul, Function.comp_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- A common law on the selected-position partitions exists exactly when an alignment law does. -/
theorem coherence_iff_alignment_law (selected : Fin n → Slot length)
    (hrows : Function.Injective (fun i => (selected i).1)) (p : Edge n → ℝ) :
    Coherent p ↔ ∃ q : Law (Alignment length), alignmentMarginals selected q = p := by
  classical
  constructor
  · rintro ⟨q, hq⟩
    let lift (P : Partition n) : Alignment length := Classical.choose (lifts_partition selected hrows P)
    have hlift (P : Partition n) : Projects selected (lift P) P :=
      Classical.choose_spec (lifts_partition selected hrows P)
    refine ⟨pushLaw lift q, ?_⟩
    funext e
    rw [← hq e, alignmentMarginals, expect_pushLaw]
    apply Finset.sum_congr rfl
    intro P _
    simp [pairMatch, hlift P e.val.1 e.val.2]
  · rintro ⟨q, hq⟩
    let proj (A : Alignment length) : Partition n := fiberPartition (fun i => A.val (selected i))
    refine ⟨pushLaw proj q, fun e => ?_⟩
    rw [← congrFun hq e, marginals, expect_pushLaw]
    apply Finset.sum_congr rfl
    intro A _
    simp [pairMatch, proj, fiberPartition_iff]

end ColumnReliability
