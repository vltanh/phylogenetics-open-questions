module

public import FastQuartetCharges.Defs
import all FastQuartetCharges.Defs

public noncomputable section

open scoped BigOperators
namespace FastQuartetCharges

attribute [local instance] Classical.propDecidable

theorem charge_polynomial (a b c d : Side) : polynomial a b c d = charged a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [polynomial, charged, indic]

theorem one_side_subtree_sum {α β : Type*} [DecidableEq α]
    (a b : Finset α) (t : α) (B : Finset β) (w : α → β → ℤ)
    (hd : Disjoint a b) (hta : t ∉ a) (htb : t ∉ b) :
    rectangle (insert t (a ∪ b)) B w =
      rectangle a B w + rectangle b B w + rectangle {t} B w := by
  have notIn : t ∉ a ∪ b := by simp [hta, htb]
  simp only [rectangle, Finset.sum_insert notIn, Finset.sum_union hd, Finset.sum_singleton]
  ring

theorem coefficient_directory_bound {t : ℕ} (length : Fin t → ℕ) (s : ℕ) :
    Nat.factorial s * (∑ I ∈ (Finset.univ : Finset (Fin t)).powersetCard s,
      ∏ i ∈ I, 6 * length i) ≤ (6 * ∑ i, length i) ^ s := by
  classical
  let w (i : Fin t) := 6 * length i
  let sets := (Finset.univ : Finset (Fin t)).powersetCard s
  let Pack := (I : ↥sets) × ((Fin s ≃ ↥I.val) × ((i : ↥I.val) → Fin (w i.val)))
  let Atom := (i : Fin t) × Fin (w i)
  let encode (payload : Pack) (j : Fin s) : Atom :=
    ⟨(payload.2.1 j).val, payload.2.2 (payload.2.1 j)⟩
  have encode_injective : Function.Injective encode := by
    rintro ⟨I, order, choice⟩ ⟨J, otherOrder, otherChoice⟩ equal
    have eqSet : I = J := by
      apply Subtype.ext
      ext i
      constructor
      · intro hi
        obtain ⟨j, hj⟩ := order.surjective ⟨i, hi⟩
        have h := congrArg Sigma.fst (congrFun equal j)
        change (order j).val = (otherOrder j).val at h
        have idx : (otherOrder j).val = i := h.symm.trans (congrArg Subtype.val hj)
        simpa only [idx] using (otherOrder j).property
      · intro hi
        obtain ⟨j, hj⟩ := otherOrder.surjective ⟨i, hi⟩
        have h := congrArg Sigma.fst (congrFun equal j)
        change (order j).val = (otherOrder j).val at h
        have idx : (order j).val = i := h.trans (congrArg Subtype.val hj)
        simpa only [idx] using (order j).property
    subst J
    have eqOrder : order = otherOrder := by
      apply Equiv.ext
      intro j
      exact Subtype.ext (congrArg Sigma.fst (congrFun equal j))
    subst otherOrder
    have eqChoice : choice = otherChoice := by
      funext i
      obtain ⟨j, rfl⟩ := order.surjective i
      exact eq_of_heq (Sigma.mk.inj_iff.mp (congrFun equal j)).2
    subst otherChoice
    rfl
  have count (I : ↥sets) :
      Fintype.card ((Fin s ≃ ↥I.val) × ((i : ↥I.val) → Fin (w i.val))) =
        s.factorial * ∏ i ∈ I.val, w i := by
    have size : Fintype.card ↥I.val = s := by
      rw [Fintype.card_coe]
      exact (Finset.mem_powersetCard.mp I.property).2
    rw [Fintype.card_prod, Fintype.card_equiv (Fintype.equivFinOfCardEq size).symm,
      Fintype.card_fin, Fintype.card_pi]
    simp only [Fintype.card_fin, Finset.prod_coe_sort]
  calc
    _ = Fintype.card Pack := by
      change s.factorial * (∑ I ∈ sets, ∏ i ∈ I, w i) = _
      rw [Fintype.card_sigma, Finset.mul_sum]
      simp_rw [count]
      exact (Finset.sum_coe_sort sets (fun I => s.factorial * ∏ i ∈ I, w i)).symm
    _ ≤ Fintype.card (Fin s → Atom) := Fintype.card_le_of_injective encode encode_injective
    _ = _ := by simp [Atom, w, Fintype.card_sigma, Finset.mul_sum]

private def flip {n : ℕ} : Choice n → Choice n
  | .absent => .absent
  | .leaf i forward => .leaf i (!forward)
  | .branch i split forward => .branch i split (!forward)

private theorem flip_twice {n : ℕ} (c : Choice n) : flip (flip c) = c := by
  cases c <;> simp [flip]

private theorem flip_left {n : ℕ} (c : Choice n) : (flip c).leftEmpty = c.rightEmpty := by
  cases c <;> simp [flip, Choice.leftEmpty, Choice.rightEmpty]

private theorem flip_right {n : ℕ} (c : Choice n) : (flip c).rightEmpty = c.leftEmpty := by
  cases c <;> simp [flip, Choice.leftEmpty, Choice.rightEmpty]

private theorem flip_present {n : ℕ} (c : Choice n) : (flip c).present = c.present := by
  cases c <;> rfl

private theorem flip_primary {n : ℕ} (c : Choice n) (h : c.present = true) :
    (flip c).primary = !c.primary := by
  cases c <;> simp [flip, Choice.primary, Choice.present] at *

private def choiceEquiv (n : ℕ) :
    Choice n ≃ Option ((Fin n × Bool) ⊕ (Fin (n - 1) × Bool × Bool)) where
  toFun
    | .absent => none
    | .leaf i f => some (.inl (i, f))
    | .branch i s f => some (.inr (i, s, f))
  invFun
    | none => .absent
    | some (.inl (i, f)) => .leaf i f
    | some (.inr (i, s, f)) => .branch i s f
  left_inv c := by cases c <;> rfl
  right_inv o := by rcases o with _ | (⟨i,f⟩ | ⟨i,s,f⟩) <;> rfl

private def leftEmptyEquiv (n : ℕ) :
    {c : Choice n // c.leftEmpty = true} ≃ Option (Fin n ⊕ Fin (n - 1)) where
  toFun c := match c.val with
    | .absent => none
    | .leaf i _ => some (.inl i)
    | .branch i _ _ => some (.inr i)
  invFun
    | none => ⟨.absent, rfl⟩
    | some (.inl i) => ⟨.leaf i false, rfl⟩
    | some (.inr i) => ⟨.branch i false false, rfl⟩
  left_inv c := by
    obtain ⟨c, empty⟩ := c
    apply Subtype.ext
    cases c with
    | absent => rfl
    | leaf i f => cases f <;> first | rfl | (change false = true at empty; cases empty)
    | branch i s f =>
      cases s <;> cases f <;> first | rfl | (change false = true at empty; cases empty)
  right_inv o := by rcases o with _ | (_ | _) <;> rfl

private theorem card_choice (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (Choice n) = 6 * n - 3 := by
  rw [Fintype.card_congr (choiceEquiv n)]
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]
  omega

private theorem card_left_empty (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card {c : Choice n // c.leftEmpty = true} = 2 * n := by
  rw [Fintype.card_congr (leftEmptyEquiv n)]
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
  omega

private def flipAll {t : ℕ} (n : Fin t → ℕ) :
    ((i : Fin t) → Choice (n i)) ≃ ((i : Fin t) → Choice (n i)) where
  toFun f i := flip (f i)
  invFun f i := flip (f i)
  left_inv f := funext fun i => flip_twice (f i)
  right_inv f := funext fun i => flip_twice (f i)

private theorem flipAll_valid {t : ℕ} {n : Fin t → ℕ} (f : (i : Fin t) → Choice (n i)) :
    Valid (flipAll n f) ↔ Valid f := by
  simp only [Valid, flipAll, Equiv.coe_fn_mk, flip_left, flip_right, and_comm]

private theorem opposite_canonical {t : ℕ} {n : Fin t → ℕ}
    (f : (i : Fin t) → Choice (n i)) (h : Valid f) :
    Canonical (flipAll n f) ↔ ¬ Canonical f := by
  classical
  let present := Finset.univ.filter fun i => (f i).present = true
  have hne : present.Nonempty := by
    obtain ⟨i, hi⟩ := h.1
    use i
    simp only [present, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hf : f i <;> simp_all [Choice.leftEmpty, Choice.present]
  let first := present.min' hne
  have mem : first ∈ present := Finset.min'_mem _ _
  have hfirst : (f first).present = true := (Finset.mem_filter.mp mem).2
  have prev : ∀ j < first, (f j).present = false := by
    intro j hj
    by_contra no
    have mem' : j ∈ present :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false no⟩
    exact (not_lt_of_ge (Finset.min'_le _ _ mem')) hj
  have atFirst (g : (i : Fin t) → Choice (n i))
      (same : ∀ i, (g i).present = (f i).present) :
      Canonical g ↔ (g first).primary = true := by
    constructor
    · rintro ⟨i, hi, before⟩
      have ipresent : (g i).present = true := by
        cases hg : g i <;> simp_all [Choice.present, Choice.primary]
      have eq : i = first := by
        apply le_antisymm
        · exact le_of_not_gt fun gt =>
            Bool.noConfusion (hfirst.symm.trans ((same first).symm.trans (before first gt)))
        · have himem : i ∈ present :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (same i).symm.trans ipresent⟩
          exact Finset.min'_le present i himem
      rw [← eq]
      exact hi
    · intro hp
      exact ⟨first, hp, fun j hj => (same j).trans (prev j hj)⟩
  rw [atFirst f (fun _ => rfl), atFirst (flipAll n f) (fun i => flip_present (f i))]
  change (flip (f first)).primary = true ↔ ¬(f first).primary = true
  rw [flip_primary _ hfirst]
  cases (f first).primary <;> simp

theorem ordered_transition_count {t : ℕ} (n : Fin t → ℕ) (hn : ∀ i, 1 ≤ n i) :
    Fintype.card {f : (i : Fin t) → Choice (n i) // Valid f} +
      2 * (∏ i, 2 * n i) = (∏ i, (6 * n i - 3)) + 1 := by
  classical
  let State := (i : Fin t) → Choice (n i)
  let leftEmpty := (Finset.univ : Finset State).filter fun f => ∀ i, (f i).leftEmpty = true
  let rightEmpty := (Finset.univ : Finset State).filter fun f => ∀ i, (f i).rightEmpty = true
  let valid := (Finset.univ : Finset State).filter Valid
  let noLeft : {f : State // ∀ i, (f i).leftEmpty = true} ≃
      ((i : Fin t) → {c : Choice (n i) // c.leftEmpty = true}) :=
    { toFun := fun f i => ⟨f.val i, f.property i⟩
      invFun := fun f => ⟨fun i => (f i).val, fun i => (f i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have leftCount : leftEmpty.card = ∏ i, 2 * n i := by
    rw [← Fintype.card_of_subtype (p := fun f : State => ∀ i, (f i).leftEmpty = true)
      leftEmpty (by intro f; simp [leftEmpty]),
      Fintype.card_congr noLeft, Fintype.card_pi]
    simp only [card_left_empty _ (hn _)]
  have rightCount : rightEmpty.card = leftEmpty.card := by
    apply Finset.card_equiv (flipAll n)
    intro f
    simp [rightEmpty, leftEmpty, flipAll, flip_left]
  have allCount : (Finset.univ : Finset State).card = ∏ i, (6 * n i - 3) := by
    rw [Finset.card_univ, Fintype.card_pi]
    simp only [card_choice _ (hn _)]
  have intersection : leftEmpty ∩ rightEmpty = {fun _ => Choice.absent} := by
    ext f
    simp only [leftEmpty, rightEmpty, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    constructor
    · intro h
      funext i
      have l := h.1 i
      have r := h.2 i
      cases hf : f i with
      | absent => rfl
      | leaf j d => cases d <;> simp_all [Choice.leftEmpty, Choice.rightEmpty]
      | branch j s d => cases s <;> cases d <;> simp_all [Choice.leftEmpty, Choice.rightEmpty]
    · rintro rfl
      exact ⟨fun _ => rfl, fun _ => rfl⟩
  have complement : valid = (Finset.univ : Finset State) \ (leftEmpty ∪ rightEmpty) := by
    ext f
    simp [valid, leftEmpty, rightEmpty, Valid, not_or, not_forall]
  have size := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (leftEmpty ∪ rightEmpty))
  have union := Finset.card_union_add_card_inter leftEmpty rightEmpty
  rw [intersection, Finset.card_singleton, rightCount, leftCount] at union
  rw [← complement, allCount] at size
  rw [Fintype.card_of_subtype (p := Valid) valid (by intro f; simp [valid])]
  omega

theorem canonical_halves_transitions {t : ℕ} (n : Fin t → ℕ) :
    2 * Fintype.card {f : (i : Fin t) → Choice (n i) // Valid f ∧ Canonical f} =
      Fintype.card {f : (i : Fin t) → Choice (n i) // Valid f} := by
  classical
  let State := (i : Fin t) → Choice (n i)
  let feasible := (Finset.univ : Finset State).filter Valid
  let first := feasible.filter Canonical
  let second := feasible.filter (fun f => ¬ Canonical f)
  have eqCount : first.card = second.card := by
    apply Finset.card_equiv (flipAll n)
    intro f
    simp only [first, second, feasible, Finset.mem_filter, Finset.mem_univ, true_and,
      flipAll_valid]
    by_cases h : Valid f
    · simp [h, opposite_canonical f h]
    · simp [h]
  have sum := Finset.card_filter_add_card_filter_not (s := feasible) (p := Canonical)
  change first.card + second.card = feasible.card at sum
  rw [Fintype.card_of_subtype (p := fun f : State => Valid f ∧ Canonical f)
    first (by intro f; simp [first, feasible]),
    Fintype.card_of_subtype (p := Valid) feasible (by intro f; simp [feasible])]
  omega

theorem coefficient_change_preserves_partition {U V : Type*} [AddGroup V]
    (base : U → V) (shift : V) (a b : U) :
    base a + shift = base b + shift ↔ base a = base b := add_right_cancel_iff

end FastQuartetCharges
