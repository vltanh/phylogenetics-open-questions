module

public import BinaryMCS.Defs

@[expose] public section

open scoped BigOperators

namespace BinaryMCS

variable {L : Type*} [DecidableEq L]

/-- The crossing-cluster witnesses used by the local triple and quartet tests. -/
theorem crossing_clusters_forbid_compatibility
    (first second : Finset (Finset L)) (X A B : Finset L) (x y z : L)
    (hA : A ∈ first) (hB : B ∈ second)
    (hXx : x ∈ X) (hXy : y ∈ X) (hXz : z ∈ X)
    (hxx : x ∈ A ∩ B) (hyA : y ∈ A) (hyB : y ∉ B) (hzA : z ∉ A) (hzB : z ∈ B) :
    ¬ rootedCompatible first second X := by
  intro compatible
  obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hxx
  rcases compatible A hA B hB with separate | leftSub | rightSub
  · exact Finset.disjoint_left.mp separate (Finset.mem_inter.mpr ⟨hxA, hXx⟩)
      (Finset.mem_inter.mpr ⟨hxB, hXx⟩)
  · exact hyB ((Finset.mem_inter.mp (leftSub (Finset.mem_inter.mpr ⟨hyA, hXy⟩))).1)
  · exact hzA ((Finset.mem_inter.mp (rightSub (Finset.mem_inter.mpr ⟨hzB, hXz⟩))).1)

theorem cover_witness_score (setCount q : ℕ) (hcount : q ≤ setCount) :
    (setCount - q) * privateSize q + q * (3 * payloadSize q) =
      threshold setCount q := by
  have payload : privateSize q + (payloadSize q - 2) = 3 * payloadSize q := by
    unfold privateSize payloadSize
    omega
  rw [← payload, Nat.mul_add, ← add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hcount]
  rfl

theorem too_few_full_gadgets (setCount q : ℕ) (hq : 0 < q)
    (retained : Fin setCount → ℕ) (full : Finset (Fin setCount))
    (hfull : full.card ≤ q - 1)
    (hbound : ∀ i, retained i ≤
      privateSize q + (if i ∈ full then payloadSize q - 1 else 0)) :
    (∑ i : Fin setCount, retained i) < threshold setCount q := by
  classical
  let surplus := payloadSize q - 1
  have partitioned :
      (∑ i : Fin setCount, (privateSize q + (if i ∈ full then surplus else 0))) =
        setCount * privateSize q + full.card * surplus := by
    simp [Finset.sum_add_distrib, Finset.sum_ite_mem, Fintype.card_fin]
  have gap : (q - 1) * surplus + 1 = q * (payloadSize q - 2) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    simp [surplus, payloadSize]
    ring
  calc
    (∑ i : Fin setCount, retained i) ≤
        ∑ i : Fin setCount, (privateSize q + (if i ∈ full then surplus else 0)) :=
      Finset.sum_le_sum (fun i _ => hbound i)
    _ = setCount * privateSize q + full.card * surplus := partitioned
    _ ≤ setCount * privateSize q + (q - 1) * surplus :=
      Nat.add_le_add_left (Nat.mul_le_mul_right surplus hfull) _
    _ < threshold setCount q := by
      unfold threshold
      omega

theorem rooting_at_retained_leaf (first second : Finset (Finset L))
    (X : Finset L) (a : L) (_ha : a ∉ X)
    (hfirst : ∀ A ∈ first, a ∉ A) (hsecond : ∀ B ∈ second, a ∉ B) :
    splitCompatible first second (insert a X) ↔ rootedCompatible first second X := by
  have trim (C : Finset L) (h : a ∉ C) : C ∩ insert a X = C ∩ X := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨hc, rfl | hx⟩
      · exact (h hc).elim
      · exact ⟨hc, hx⟩
    · rintro ⟨hc, hx⟩
      exact ⟨hc, Or.inr hx⟩
  constructor
  · intro compatible A hA B hB
    have separate := compatible A hA B hB
    rw [trim A (hfirst A hA), trim B (hsecond B hB)] at separate
    rcases separate with sep | sep | sep | cover
    · exact Or.inl sep
    · exact Or.inr (Or.inl sep)
    · exact Or.inr (Or.inr sep)
    · have h := cover (Finset.mem_insert_self a X)
      rcases Finset.mem_union.mp h with haa | hab
      · exact (hfirst A hA haa).elim
      · exact (hsecond B hB hab).elim
  · intro compatible A hA B hB
    rw [trim A (hfirst A hA), trim B (hsecond B hB)]
    rcases compatible A hA B hB with sep | sep | sep
    · exact Or.inl sep
    · exact Or.inr (Or.inl sep)
    · exact Or.inr (Or.inr (Or.inl sep))

/-- The optimum identity from the two directions of the anchor construction. -/
theorem retained_anchor_optimum (original anchors : Finset L)
    (rooted unrooted : Finset L → Prop)
    (_hdisjoint : Disjoint original anchors) (hsize : original.card < anchors.card)
    (hadd : ∀ X ⊆ original, rooted X → unrooted (X ∪ anchors))
    (horient : ∀ Y ⊆ original ∪ anchors, unrooted Y →
      (Y ∩ anchors).Nonempty → rooted (Y ∩ original))
    (X : Finset L) (hX : X ⊆ original) (hroot : rooted X)
    (hmax : ∀ Z ⊆ original, rooted Z → Z.card ≤ X.card) :
    unrooted (X ∪ anchors) ∧
      ∀ Y ⊆ original ∪ anchors, unrooted Y → Y.card ≤ X.card + anchors.card := by
  refine ⟨hadd X hX hroot, ?_⟩
  intro Y hY hy
  by_cases retains : (Y ∩ anchors).Nonempty
  · have hYo : Y ∩ original ⊆ original := Finset.inter_subset_right
    have hYa : Y ∩ anchors ⊆ anchors := Finset.inter_subset_right
    have combine : Y = (Y ∩ original) ∪ (Y ∩ anchors) := by
      ext y
      constructor
      · intro h
        rcases Finset.mem_union.mp (hY h) with ho | ha
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, ho⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, ha⟩)
      · intro h
        rcases Finset.mem_union.mp h with h | h <;> exact (Finset.mem_inter.mp h).1
    calc
      Y.card = ((Y ∩ original) ∪ (Y ∩ anchors)).card := congrArg Finset.card combine
      _ ≤ (Y ∩ original).card + (Y ∩ anchors).card := Finset.card_union_le _ _
      _ ≤ X.card + anchors.card := Nat.add_le_add (hmax _ hYo (horient Y hY hy retains))
        (Finset.card_le_card hYa)
  · have hYo : Y ⊆ original := by
      intro y h
      rcases Finset.mem_union.mp (hY h) with ho | ha
      · exact ho
      · exact (retains ⟨y, Finset.mem_inter.mpr ⟨h, ha⟩⟩).elim
    exact (Finset.card_le_card hYo).trans (by omega)

/-- The retained clusters satisfy the printed refinement threshold on a
family with no disjoint pair of triples. -/
theorem printed_threshold_obstruction :
    printedSecond ⊆ printedFirst ∧
      (Finset.univ : Finset (Fin 17)).card = 5 * 3 + 2 ∧
      ∀ i j : Fin 3, i ≠ j → ¬ Disjoint (printedTriples i) (printedTriples j) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro i j _ separate
  have common (i : Fin 3) : 0 ∈ printedTriples i := by
    fin_cases i <;> decide +kernel
  exact Finset.disjoint_left.mp separate (common i) (common j)

end BinaryMCS
