module

public import AstralRatio.Counts

@[expose] public section

namespace AstralRatio

variable {k H M : ℕ}

def pSet (q : Support k H M) : Finset (Fin k) := q.2.1.1
def bSet (q : Support k H M) : Finset (Fin H) := q.2.2.1.1
def cSet (q : Support k H M) : Finset (Fin M) := q.2.2.2.1.1
def dSet (q : Support k H M) : Finset (Fin M) := q.2.2.2.2.1

@[simp] theorem pSet_card (q : Support k H M) : (pSet q).card = q.1.1.1.val :=
  (Finset.mem_powersetCard.mp q.2.1.2).2
@[simp] theorem bSet_card (q : Support k H M) : (bSet q).card = q.1.1.2.1.val :=
  (Finset.mem_powersetCard.mp q.2.2.1.2).2
@[simp] theorem cSet_card (q : Support k H M) : (cSet q).card = q.1.1.2.2.1.val :=
  (Finset.mem_powersetCard.mp q.2.2.2.1.2).2
@[simp] theorem dSet_card (q : Support k H M) : (dSet q).card = q.1.1.2.2.2.val :=
  (Finset.mem_powersetCard.mp q.2.2.2.2.2).2

def aCount (q : Support k H M) : Fin 5 :=
  ⟨q.1.1.1.val + q.1.1.2.1.val, Nat.lt_succ_iff.mpr
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (le_of_eq q.1.2)))⟩

def outgroupPresent (q : Support k H M) : Bool :=
  decide (∃ j ∈ dSet q, j.val + 1 = M)

theorem outgroup_positive (q : Support k H M) (hr : outgroupPresent q = true) :
    1 ≤ q.1.1.2.2.2.val := by
  have he : ∃ j ∈ dSet q, j.val + 1 = M := of_decide_eq_true hr
  obtain ⟨j, hj, _⟩ := he
  have hc := Finset.card_pos.mpr (show (dSet q).Nonempty from ⟨j, hj⟩)
  rw [dSet_card] at hc
  omega

theorem support_diagram_valid (q : Support k H M) :
    diagramValid (aCount q) q.1.1.2.2.1 (outgroupPresent q) := by
  have hs := q.1.2
  unfold countTotal at hs
  simp only [diagramValid, aCount, Fin.val_mk]
  constructor
  · omega
  · intro hr
    have hd := outgroup_positive q hr
    omega

@[simp] def sortFinset {α : Type*} [LinearOrder α] (s : Finset α) : List α :=
  s.sort

def selectedList (q : Support k H M) : List (Fin k) := (pSet q).sort (· ≤ ·)

@[simp] theorem selected_length (q : Support k H M) :
    (selectedList q).length = q.1.1.1.val := by
  simp [selectedList]

theorem selected_nodup (q : Support k H M) : (selectedList q).Nodup := by
  exact Finset.sort_nodup (pSet q) (· ≤ ·)

@[simp] theorem selected_mem (q : Support k H M) (i : Fin k) :
    i ∈ selectedList q ↔ i ∈ pSet q := by simp [selectedList]

def position (q : Support k H M) (i : Fin k) : Option (Fin 4) :=
  if hi : i ∈ selectedList q then
    some ⟨(selectedList q).idxOf i, Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hi)
      (Nat.le_trans (le_of_eq (selected_length q)) (Nat.le_of_lt_succ q.1.1.1.isLt))⟩
  else none

theorem position_none (q : Support k H M) (i : Fin k) :
    position q i = none ↔ i ∉ pSet q := by
  by_cases hi : i ∈ pSet q
  · have hs := (selected_mem q i).mpr hi
    simp [position, hi, hs]
  · have hs : i ∉ selectedList q := fun h => hi ((selected_mem q i).mp h)
    simp [position, hi, hs]

theorem position_get (q : Support k H M) (i : Fin k) (s : Fin 4) :
    position q i = some s ↔ (selectedList q)[s.val]? = some i := by
  constructor
  · intro h
    unfold position at h
    split_ifs at h with hi
    · have he := Option.some.inj h
      have hv := congrArg Fin.val he
      rw [← hv]
      exact List.getElem?_idxOf hi
  · intro h
    obtain ⟨hb, hget⟩ := List.getElem?_eq_some_iff.mp h
    have hi : i ∈ selectedList q := hget ▸ List.getElem_mem hb
    have hidx : (selectedList q).idxOf i < (selectedList q).length :=
      List.idxOf_lt_length_iff.mpr hi
    have hidxget : (selectedList q)[(selectedList q).idxOf i] = i := by simp
    have heq : (selectedList q).idxOf i = s.val :=
      (selected_nodup q).getElem_inj_iff.mp (hidxget.trans hget.symm)
    simp [position, hi, Option.some.injEq, Fin.ext_iff, heq]

theorem position_bound (q : Support k H M) (i : Fin k) (s : Fin 4)
    (hs : position q i = some s) : s.val < q.1.1.1.val := by
  obtain ⟨hb, _⟩ := List.getElem?_eq_some_iff.mp ((position_get q i s).mp hs)
  simpa using hb

theorem position_injective (q : Support k H M) (i j : Fin k) (s : Fin 4)
    (hi : position q i = some s) (hj : position q j = some s) : i = j := by
  exact Option.some.inj (((position_get q i s).mp hi).symm.trans
    ((position_get q j s).mp hj))

theorem position_surjective (q : Support k H M) (s : Fin 4)
    (hs : s.val < q.1.1.1.val) : ∃ i, position q i = some s := by
  have hb : s.val < (selectedList q).length := by simpa using hs
  refine ⟨(selectedList q)[s.val], (position_get q _ s).mpr ?_⟩
  simp [hb]

def truth (q : Support k H M) : Fin 4 :=
  rawState (smallCentral (aCount q) q.1.1.2.2.1 (outgroupPresent q))

def ballot (q : Support k H M) (i : Fin k) : Fin 4 :=
  match position q i with
  | none => truth q
  | some s => rawState (smallMoved (aCount q) q.1.1.2.2.1 (outgroupPresent q) s)

def siteProfileCost (q : Support k H M) (r : Fin 4) : ℚ :=
  ∑ i : Fin k, (delta (ballot q i) r : ℚ)

def profileCost (t : Support k H M → Fin 4) : ℚ := ∑ q, siteProfileCost q (t q)

def selectedEmbedding (q : Support k H M) : Fin q.1.1.1.val ↪ Fin k where
  toFun j := (selectedList q).get ⟨j.val, by simpa using j.isLt⟩
  inj' := by
    intro i j hij
    have h := (selected_nodup q).get_inj_iff.mp hij
    exact Fin.ext (congrArg (fun x : Fin (selectedList q).length => x.val) h)

theorem selected_embedding_range (q : Support k H M) (i : Fin k) :
    i ∈ Set.range (selectedEmbedding q) ↔ i ∈ pSet q := by
  constructor
  · rintro ⟨j, rfl⟩
    have h := List.get_mem (selectedList q) ⟨j.val, by simpa using j.isLt⟩
    exact (selected_mem q _).mp h
  · intro hi
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((selected_mem q i).mpr hi)
    refine ⟨⟨j.val, by simpa using j.isLt⟩, ?_⟩
    simpa [selectedEmbedding] using hj

def slotEmbedding (p : Fin 5) : Fin p.val ↪ Fin 4 where
  toFun i := ⟨i.val, by omega⟩
  inj' := by
    intro i j h
    exact Fin.ext (congrArg (fun x : Fin 4 => x.val) h)

theorem selected_position (q : Support k H M) (j : Fin q.1.1.1.val) :
    position q (selectedEmbedding q j) = some (slotEmbedding q.1.1.1 j) := by
  apply (position_get q _ _).mpr
  simp [selectedEmbedding, slotEmbedding, selected_length, j.isLt]

/-- Reindexing the selected movable taxa proves the actual k-ballot cost
    formula. Unselected inputs contribute the central resolution. -/
theorem site_profile_formula (q : Support k H M) (target : Fin 4) :
    siteProfileCost q target = (k : ℚ) * (delta (truth q) target : ℚ) +
      (smallCorrection q.1.1.1 (aCount q) q.1.1.2.2.1
        (outgroupPresent q) target : ℚ) := by
  classical
  let g : Fin k → ℤ := fun i => delta (ballot q i) target - delta (truth q) target
  let f : Fin q.1.1.1.val → ℤ := fun j =>
    delta (rawState (smallMoved (aCount q) q.1.1.2.2.1
      (outgroupPresent q) (slotEmbedding q.1.1.1 j))) target - delta (truth q) target
  have hselected : (∑ j, f j) = ∑ i, g i := by
    apply Fintype.sum_of_injective (selectedEmbedding q) (selectedEmbedding q).injective
    · intro i hi
      have hn : i ∉ pSet q := fun h => hi ((selected_embedding_range q i).mpr h)
      have hp : position q i = none := (position_none q i).mpr hn
      simp [g, ballot, hp]
    · intro j
      simp [f, g, ballot, selected_position]
  have hslots : (∑ j, f j) = smallCorrection q.1.1.1 (aCount q)
      q.1.1.2.2.1 (outgroupPresent q) target := by
    unfold smallCorrection
    apply Fintype.sum_of_injective (slotEmbedding q.1.1.1) (slotEmbedding q.1.1.1).injective
    · intro x hx
      have hn : ¬ x.val < q.1.1.1.val := by
        intro h
        exact hx ⟨⟨x.val, h⟩, Fin.ext rfl⟩
      simp [hn]
    · intro j
      simp [f, truth, slotEmbedding, j.isLt]
  have hz : (∑ i : Fin k, delta (ballot q i) target) =
      (k : ℤ) * delta (truth q) target +
        smallCorrection q.1.1.1 (aCount q) q.1.1.2.2.1 (outgroupPresent q) target := by
    rw [hslots] at hselected
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hselected
    linarith
  unfold siteProfileCost
  exact_mod_cast hz

theorem support_small_cost_chart (q : Support k H M) :
    smallCorrection q.1.1.1 (aCount q) q.1.1.2.2.1 (outgroupPresent q) (truth q) =
        (supportErrors k H M q : ℤ) ∧
    (∀ target : Fin 4, target ≠ truth q →
      -1 ≤ smallCorrection q.1.1.1 (aCount q) q.1.1.2.2.1 (outgroupPresent q) target ∧
      smallCorrection q.1.1.1 (aCount q) q.1.1.2.2.1 (outgroupPresent q) target ≤ 0) ∧
    (∀ x : Fin 4, x.val < q.1.1.1.val →
      rawState (smallMoved (aCount q) q.1.1.2.2.1 (outgroupPresent q) x) ≠ truth q →
      smallCorrection q.1.1.1 (aCount q) q.1.1.2.2.1 (outgroupPresent q)
        (rawState (smallMoved (aCount q) q.1.1.2.2.1 (outgroupPresent q) x)) = -1) := by
  simpa [aCount, truth, supportErrors] using small_cost_chart q.1.1.1 q.1.1.2.1
    q.1.1.2.2.1 q.1.1.2.2.2 q.1.2 (outgroupPresent q) (outgroup_positive q)

@[simp] theorem site_central_cost (q : Support k H M) :
    siteProfileCost q (truth q) = (supportErrors k H M q : ℚ) := by
  rw [site_profile_formula]
  simp only [delta, eq_self, if_true, Int.cast_zero, mul_zero, zero_add]
  exact_mod_cast (support_small_cost_chart q).1

theorem site_other_cost (q : Support k H M) (target : Fin 4) (ht : target ≠ truth q) :
    (k : ℚ) - 1 ≤ siteProfileCost q target ∧ siteProfileCost q target ≤ k := by
  have hc := (support_small_cost_chart q).2.1 target ht
  have hl : (-1 : ℚ) ≤ (smallCorrection q.1.1.1 (aCount q) q.1.1.2.2.1
      (outgroupPresent q) target : ℚ) := by exact_mod_cast hc.1
  have hu : (smallCorrection q.1.1.1 (aCount q) q.1.1.2.2.1
      (outgroupPresent q) target : ℚ) ≤ 0 := by exact_mod_cast hc.2
  rw [site_profile_formula]
  simp [delta, Ne.symm ht]
  constructor <;> linarith

theorem changed_ballot_cost (q : Support k H M) (i : Fin k)
    (hi : ballot q i ≠ truth q) : siteProfileCost q (ballot q i) = (k : ℚ) - 1 := by
  cases hp : position q i with
  | none => simp [ballot, hp] at hi
  | some x =>
    have hx := position_bound q i x hp
    have hchange : rawState (smallMoved (aCount q) q.1.1.2.2.1
        (outgroupPresent q) x) ≠ truth q := by simpa [ballot, hp] using hi
    have hc := (support_small_cost_chart q).2.2 x hx hchange
    rw [site_profile_formula]
    simp [ballot, hp, delta, Ne.symm hchange, hc, sub_eq_add_neg]

theorem site_profile_nonneg_gain (hk : 3 ≤ k) (q : Support k H M) (target : Fin 4) :
    (supportErrors k H M q : ℚ) ≤ siteProfileCost q target := by
  by_cases ht : target = truth q
  · simp [ht]
  · have h := (site_other_cost q target ht).1
    have he : (supportErrors k H M q : ℚ) ≤ 2 :=
      by exact_mod_cast support_errors_le_two k H M q
    have hkq : (3 : ℚ) ≤ k := by exact_mod_cast hk
    linarith

theorem site_profile_positive_gain (hk : 4 ≤ k) (q : Support k H M) (target : Fin 4)
    (ht : target ≠ truth q) :
    (supportErrors k H M q : ℚ) < siteProfileCost q target := by
  have h := (site_other_cost q target ht).1
  have he : (supportErrors k H M q : ℚ) ≤ 2 :=
    by exact_mod_cast support_errors_le_two k H M q
  have hkq : (4 : ℚ) ≤ k := by exact_mod_cast hk
  linarith

theorem central_profile_cost : profileCost (truth : Support k H M → Fin 4) =
    instanceOpt k H M := by
  unfold profileCost
  simp_rw [site_central_cost, ← support_kind_errors]
  exact support_baseline k H M

theorem central_profile_optimal (hk : 3 ≤ k) (t : Support k H M → Fin 4) :
    instanceOpt k H M ≤ profileCost t := by
  rw [← central_profile_cost]
  unfold profileCost
  apply Finset.sum_le_sum
  intro q _
  simpa using site_profile_nonneg_gain hk q (t q)

theorem central_profile_unique (hk : 4 ≤ k) (t : Support k H M → Fin 4)
    (ht : profileCost t = instanceOpt k H M) : t = truth := by
  funext q
  by_contra hq
  have hstrict : profileCost (truth : Support k H M → Fin 4) < profileCost t := by
    apply Finset.sum_lt_sum
    · intro s _
      simpa using site_profile_nonneg_gain (show 3 ≤ k by omega) s (t s)
    · exact ⟨q, Finset.mem_univ _, by simpa using site_profile_positive_gain hk q (t q) hq⟩
  rw [central_profile_cost, ht] at hstrict
  exact (lt_irrefl _ hstrict)

end AstralRatio
