module

public import DirectProfileCount.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Finset

namespace DirectProfileCount

private abbrev Canonical (n : ℕ) := {z : Labeling n // canonical z}

private noncomputable instance canonicalFintype (n : ℕ) : Fintype (Canonical n) := Fintype.ofFinite _

private def appendLabel {n : ℕ} (z : Labeling n) (j : Fin (n + 1)) : Labeling (n + 1) :=
  Fin.lastCases j (fun i => (z i).castSucc)

private theorem fixed_of_used {n : ℕ} (z : Canonical n) {j : Fin n} (hj : j ∈ labelsUsed z.1) :
    z.1 j = j := by
  obtain ⟨i, -, rfl⟩ := mem_image.mp hj
  exact (z.2 i).1

private def extension {n : ℕ} (z : Canonical n) (choice : Option {j // j ∈ labelsUsed z.1}) :
    Canonical (n + 1) := by
  let label := choice.elim (Fin.last n) (fun j => j.1.castSucc)
  refine ⟨appendLabel z.1 label, ?_⟩
  intro i
  induction i using Fin.lastCases with
  | cast i => exact ⟨by simpa [appendLabel] using congrArg Fin.castSucc (z.2 i).1,
      by simpa [appendLabel] using (z.2 i).2⟩
  | last =>
    have hlabel : appendLabel z.1 label label = label := by
      cases choice with
      | none => simp [label, appendLabel]
      | some j => simp [label, appendLabel, fixed_of_used z j.2]
    simpa [appendLabel] using And.intro hlabel (Fin.le_last label)

private def previous {n : ℕ} (w : Canonical (n + 1)) : Canonical n := by
  let label (i : Fin n) : Fin n := ⟨(w.1 i.castSucc).val, lt_of_le_of_lt (w.2 i.castSucc).2 i.isLt⟩
  have hcast (i : Fin n) : (label i).castSucc = w.1 i.castSucc := rfl
  refine ⟨label, fun i => ⟨?_, by exact (w.2 i.castSucc).2⟩⟩
  exact Fin.castSucc_injective n (by rw [hcast, hcast, (w.2 i.castSucc).1])

private theorem previous_extend {n : ℕ} (z : Canonical n) (choice : Option {j // j ∈ labelsUsed z.1}) :
    previous (extension z choice) = z := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  simp [previous, extension, appendLabel]

private theorem appendLast_used {n : ℕ} (w : Canonical (n + 1)) (j : Fin n)
    (hj : w.1 (Fin.last n) = j.castSucc) : j ∈ labelsUsed (previous w).1 := by
  apply mem_image.mpr
  refine ⟨j, mem_univ _, Fin.castSucc_injective n ?_⟩
  change w.1 j.castSucc = j.castSucc
  simpa [hj] using (w.2 (Fin.last n)).1

private def recoverChoice {n : ℕ} (w : Canonical (n + 1)) : Option {j // j ∈ labelsUsed (previous w).1} :=
  if h : w.1 (Fin.last n) = Fin.last n then none else
    let j := (w.1 (Fin.last n)).castLT (Fin.val_lt_last h)
    some ⟨j, appendLast_used w j rfl⟩

private theorem extension_injective {n : ℕ} (z : Canonical n) :
    Function.Injective (extension z) := by
  intro a b hab
  have h : a.elim (Fin.last n) (fun j => j.1.castSucc) =
      b.elim (Fin.last n) (fun j => j.1.castSucc) := by
    simpa [extension, appendLabel] using congrArg (fun w : Canonical (n + 1) => w.1 (Fin.last n)) hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact (Fin.castSucc_ne_last b.1 h.symm).elim
  | some a =>
    cases b with
    | none => exact (Fin.castSucc_ne_last a.1 h).elim
    | some b => exact congrArg some (Subtype.ext (Fin.castSucc_injective n h))

private def extensionEquiv (n : ℕ) :
    (Σ z : Canonical n, Option {j // j ∈ labelsUsed z.1}) ≃ Canonical (n + 1) :=
  Equiv.ofBijective (fun choice => extension choice.1 choice.2) (by
    constructor
    · rintro ⟨a, j⟩ ⟨b, k⟩ h
      have hab : a = b := by
        simpa only [previous_extend] using congrArg previous h
      subst b
      exact congrArg (Sigma.mk a) (extension_injective a h)
    · intro w
      refine ⟨⟨previous w, recoverChoice w⟩, ?_⟩
      apply Subtype.ext
      funext i
      induction i using Fin.lastCases with
      | cast i => simp [extension, appendLabel, previous]
      | last =>
        change (appendLabel _ _) (Fin.last n) = _
        rw [appendLabel, Fin.lastCases_last]
        change (recoverChoice w).elim (Fin.last n) _ = _
        unfold recoverChoice
        split
        · exact ‹w.1 (Fin.last n) = Fin.last n›.symm
        · rfl)

private theorem used_append {n : ℕ} (z : Labeling n) (j : Fin (n + 1)) :
    labelsUsed (appendLabel z j) = insert j ((labelsUsed z).map (Fin.castSuccEmb : Fin n ↪ _)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    induction i using Fin.lastCases with
    | last => simp [appendLabel]
    | cast i =>
      apply mem_insert_of_mem
      exact mem_map.mpr ⟨z i, mem_image_of_mem _ (mem_univ i), by simp [appendLabel]⟩
  · intro hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_image.mpr ⟨Fin.last n, mem_univ _, by simp [appendLabel]⟩
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨k, -, rfl⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨k.castSucc, mem_univ _, by simp [appendLabel]⟩

private theorem blockSize_append {n : ℕ} (z : Labeling n) (j : Fin (n + 1)) (k : Fin n) :
    blockSize (appendLabel z j) k.castSucc = blockSize z k + (if j = k.castSucc then 1 else 0) := by
  let old := (univ.filter fun i => z i = k).map (Fin.castSuccEmb : Fin n ↪ Fin (n + 1))
  have hfilter : univ.filter (fun i => appendLabel z j i = k.castSucc) =
      if j = k.castSucc then insert (Fin.last n) old else old := by
    ext i
    rw [Finset.mem_filter]
    simp only [mem_univ, true_and]
    induction i using Fin.lastCases with
    | last => by_cases hj : j = k.castSucc <;>
        simp [mem_filter, appendLabel, old, hj]
    | cast i => by_cases hj : j = k.castSucc <;>
        simp [mem_filter, appendLabel, old, hj]
  have hlast : Fin.last n ∉ old := by simp [old]
  unfold blockSize
  rw [hfilter]
  by_cases hj : j = k.castSucc
  · rw [ite_eq_left hj, ite_eq_left hj, card_insert_of_notMem hlast]
    simp [old]
  · simp [hj, old]

private theorem blockSize_last {n : ℕ} (z : Labeling n) :
    blockSize (appendLabel z (Fin.last n)) (Fin.last n) = 1 := by
  unfold blockSize
  have hfilter : univ.filter (fun i => appendLabel z (Fin.last n) i = Fin.last n) = {Fin.last n} := by
    ext i
    rw [Finset.mem_filter]
    simp only [mem_univ, true_and]
    induction i using Fin.lastCases with
    | last => simp [appendLabel]
    | cast i => simp [appendLabel]
  rw [hfilter, card_singleton]

private theorem count_extend_none {n : ℕ} (z : Canonical n) :
    (labelsUsed (extension z none).1).card = (labelsUsed z.1).card + 1 := by
  change (labelsUsed (appendLabel z.1 (Fin.last n))).card = _
  rw [used_append, card_insert_of_notMem (by simp [mem_map, Fin.castSucc_ne_last]), card_map]

private theorem count_extend_some {n : ℕ} (z : Canonical n) (j : {j // j ∈ labelsUsed z.1}) :
    (labelsUsed (extension z (some j)).1).card = (labelsUsed z.1).card := by
  change (labelsUsed (appendLabel z.1 j.1.castSucc)).card = _
  have hj : j.1.castSucc ∈ (labelsUsed z.1).map (Fin.castSuccEmb : Fin n ↪ Fin (n + 1)) :=
    mem_map.mpr ⟨j.1, j.2, rfl⟩
  rw [used_append, insert_eq_of_mem hj, card_map]

private theorem weight_extend_none {n : ℕ} (gamma : ℝ) (z : Canonical n) :
    partitionWeight gamma (extension z none).1 = gamma * partitionWeight gamma z.1 := by
  change partitionWeight gamma (appendLabel z.1 (Fin.last n)) = _
  unfold partitionWeight
  rw [used_append, prod_insert (by simp [mem_map, Fin.castSucc_ne_last]), blockSize_last, prod_map]
  simp [rising, blockSize_append, Ne.symm (Fin.castSucc_ne_last _)]

private theorem weight_extend_some {n : ℕ} (gamma : ℝ) (z : Canonical n)
    (j : {j // j ∈ labelsUsed z.1}) :
    partitionWeight gamma (extension z (some j)).1 =
       (gamma + blockSize z.1 j.1) * partitionWeight gamma z.1 := by
  change partitionWeight gamma (appendLabel z.1 j.1.castSucc) = _
  unfold partitionWeight
  have hj : j.1.castSucc ∈ (labelsUsed z.1).map (Fin.castSuccEmb : Fin n ↪ Fin (n + 1)) :=
    mem_map.mpr ⟨j.1, j.2, rfl⟩
  rw [used_append, insert_eq_of_mem hj, prod_map]
  rw [← prod_erase_mul _ _ j.2, ← prod_erase_mul _ _ j.2]
  have hrest : (∏ x ∈ (labelsUsed z.1).erase j.1,
      rising gamma (blockSize (appendLabel z.1 j.1.castSucc) (Fin.castSuccEmb x))) =
      ∏ x ∈ (labelsUsed z.1).erase j.1, rising gamma (blockSize z.1 x) := by
    apply prod_congr rfl
    intro x hx
    change rising gamma (blockSize (appendLabel z.1 j.1.castSucc) x.castSucc) = _
    simp [blockSize_append, (mem_erase.mp hx).1.symm]
  change (∏ x ∈ (labelsUsed z.1).erase j.1, _) *
    rising gamma (blockSize (appendLabel z.1 j.1.castSucc) j.1.castSucc) = _
  rw [hrest, blockSize_append]
  simp only [ite_true]
  have hsucc : rising gamma (blockSize z.1 j.1 + 1) = rising gamma (blockSize z.1 j.1) *
      (gamma + (blockSize z.1 j.1 : ℝ)) := prod_range_succ _ _
  rw [hsucc]
  ring

private def degreeTerm {n : ℕ} (gamma : ℝ) (h : ℕ) (z : Canonical n) : ℝ :=
  if (labelsUsed z.1).card = h then partitionWeight gamma z.1 else 0

private theorem countWeight_as_sum (gamma : ℝ) (n h : ℕ) :
    countWeight gamma n h = ∑ z : Canonical n, degreeTerm gamma h z := by
  classical
  let valid := (univ : Finset (Labeling n)).filter canonical
  have hValid (z : Labeling n) : z ∈ valid ↔ canonical z := by simp [valid]
  symm
  unfold degreeTerm
  have hs := Finset.sum_subtype (F := canonicalFintype n) valid hValid
    (fun z => if (labelsUsed z).card = h then partitionWeight gamma z else 0)
  rw [← hs, ← sum_filter]
  unfold countWeight
  rw [filter_filter]

private theorem sum_blockSizes {n : ℕ} (z : Labeling n) :
    ∑ j ∈ labelsUsed z, blockSize z j = n := by
  simpa [labelsUsed, blockSize] using (card_eq_sum_card_image z univ).symm

private theorem sum_join_weights {n : ℕ} (gamma : ℝ) (z : Canonical n) :
    (∑ j : {j // j ∈ labelsUsed z.1}, (gamma + blockSize z.1 j.1)) =
      (n : ℝ) + gamma * (labelsUsed z.1).card := by
  have hs : (∑ j ∈ labelsUsed z.1, (gamma + (blockSize z.1 j : ℝ))) =
        (∑ j : {j // j ∈ labelsUsed z.1}, (gamma + (blockSize z.1 j.1 : ℝ))) :=
    Finset.sum_subtype (labelsUsed z.1) (fun _ => Iff.rfl) _
  rw [← hs, sum_add_distrib, sum_const, ← Nat.cast_sum, sum_blockSizes, nsmul_eq_mul]
  ring

private theorem extend_total {n : ℕ} (gamma : ℝ) (h : ℕ) (z : Canonical n) :
    (∑ j : Option {j // j ∈ labelsUsed z.1}, degreeTerm gamma (h + 1) (extension z j)) =
      ((n : ℝ) + gamma * (h + 1)) * degreeTerm gamma (h + 1) z + gamma * degreeTerm gamma h z := by
  classical
  have hbirth : degreeTerm gamma (h + 1) (extension z none) = gamma * degreeTerm gamma h z := by
    simp [degreeTerm, count_extend_none, weight_extend_none, mul_ite]
  have hjoin : (∑ j : {j // j ∈ labelsUsed z.1}, degreeTerm gamma (h + 1) (extension z (some j))) =
      ((n : ℝ) + gamma * (h + 1)) * degreeTerm gamma (h + 1) z := by
    simp only [degreeTerm, count_extend_some, weight_extend_some]
    by_cases hcard : (labelsUsed z.1).card = h + 1
    · simp only [hcard, ite_true]
      rw [← sum_mul, sum_join_weights, hcard]
      push_cast
      rfl
    · simp [hcard]
  rw [Fintype.sum_option, hbirth, hjoin, add_comm]

theorem count_recurrence (gamma : ℝ) (n h : ℕ) :
    countWeight gamma (n + 1) (h + 1) =
      ((n : ℝ) + gamma * (h + 1)) * countWeight gamma n (h + 1) +
        gamma * countWeight gamma n h := by
  classical
  simp only [countWeight_as_sum]
  calc
    _ = ∑ c : Σ z : Canonical n, Option {j // j ∈ labelsUsed z.1},
        degreeTerm gamma (h + 1) (extension c.1 c.2) :=
      Fintype.sum_equiv (extensionEquiv n).symm _ _ (fun z => by
        change degreeTerm gamma (h + 1) z = degreeTerm gamma (h + 1)
          ((extensionEquiv n) ((extensionEquiv n).symm z))
        rw [Equiv.apply_symm_apply])
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp only [extend_total, sum_add_distrib, ← mul_sum]

end DirectProfileCount
