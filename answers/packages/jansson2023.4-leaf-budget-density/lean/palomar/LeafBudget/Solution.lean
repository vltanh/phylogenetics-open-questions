import Mathlib

namespace LeafBudgetChallenge

structure Triplet where
  left : ℕ
  right : ℕ
  out : ℕ
  deriving DecidableEq

def Proper (t : Triplet) : Prop :=
  t.left ≠ t.right ∧ t.left ≠ t.out ∧ t.right ≠ t.out

def support (t : Triplet) : Finset ℕ := {t.left, t.right, t.out}

def Laminar (H : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def TreeOn (S : Finset ℕ) (H : Finset (Finset ℕ)) : Prop :=
  S.Nonempty ∧ S ∈ H ∧
  (∀ x ∈ S, {x} ∈ H) ∧
  (∀ C ∈ H, C.Nonempty ∧ C ⊆ S) ∧ Laminar H

def Displays (S : Finset ℕ) (H : Finset (Finset ℕ)) (t : Triplet) : Prop :=
  support t ⊆ S ∧ ∃ C ∈ H, t.left ∈ C ∧ t.right ∈ C ∧ t.out ∉ C

def restrict (H : Finset (Finset ℕ)) (S : Finset ℕ) : Finset (Finset ℕ) :=
  (H.image (fun C => C ∩ S)).filter Finset.Nonempty

def complete (S : Finset ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  insert S (F ∪ S.image (fun x => {x}))

def suffixes (S : Finset ℕ) : Finset (Finset ℕ) :=
  S.image (fun j => S.filter (fun x => j ≤ x))

def caterpillar (S : Finset ℕ) : Finset (Finset ℕ) := complete S (suffixes S)

noncomputable def score {ι : Type*} (I : Finset ι) (t : ι → Triplet)
    (w : ι → ℚ) (S : Finset ℕ) (H : Finset (Finset ℕ)) : ℚ := by
  classical
  exact ∑ i ∈ I, if Displays S H (t i) then w i else 0

noncomputable def mass {ι : Type*} (I : Finset ι) (t : ι → Triplet)
    (w : ι → ℚ) (S : Finset ℕ) : ℚ := by
  classical
  exact ∑ i ∈ I, if support (t i) ⊆ S then w i else 0

noncomputable def hyperMass {ι : Type*} (I : Finset ι) (e : ι → Finset ℕ)
    (w : ι → ℚ) (S : Finset ℕ) : ℚ := by
  classical
  exact ∑ i ∈ I, if e i ⊆ S then w i else 0

def Compatible {ι : Type*} (I : Finset ι) (t : ι → Triplet)
    (U : Finset ℕ) (H : Finset (Finset ℕ)) : Prop :=
  TreeOn U H ∧ ∀ i ∈ I, Proper (t i) ∧ Displays U H (t i)

def BudgetFeasible (U : Finset ℕ) (k : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ U ∧ S.card = k ∧ S.Nonempty

def PairTriplet (p : ℕ × ℕ) : Triplet := ⟨p.1 + 1, p.2 + 1, 0⟩

def lift (V : Finset ℕ) : Finset ℕ := insert 0 (V.image Nat.succ)

def unlift (S : Finset ℕ) : Finset ℕ := (S.erase 0).image Nat.pred

noncomputable def edgeMass (E : Finset (ℕ × ℕ)) (w : (ℕ × ℕ) → ℚ)
    (V : Finset ℕ) : ℚ := by
  classical
  exact ∑ p ∈ E, if p.1 ∈ V ∧ p.2 ∈ V then w p else 0

theorem restriction_tree {U S : Finset ℕ} {H : Finset (Finset ℕ)}
    (hH : TreeOn U H) (hS : S.Nonempty) (hSU : S ⊆ U) :
    TreeOn S (restrict H S) := by
  classical
  rcases hH with ⟨hU, hroot, hsing, hsub, hlam⟩
  have hUS : U ∩ S = S := Finset.inter_eq_right.mpr hSU
  refine ⟨hS, ?_, ?_, ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨?_, hS⟩
    exact Finset.mem_image.mpr ⟨U, hroot, hUS⟩
  · intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨?_, Finset.singleton_nonempty x⟩
    apply Finset.mem_image.mpr
    refine ⟨{x}, hsing x (hSU hx), ?_⟩
    ext y
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · intro hy
      subst y
      exact ⟨rfl, hx⟩
  · intro C hC
    obtain ⟨himage, hne⟩ := Finset.mem_filter.mp hC
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp himage
    exact ⟨hne, Finset.inter_subset_right⟩
  · intro A hA B hB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hA).1
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
    rcases hlam a ha b hb with hab | hba | hd
    · exact Or.inl (fun x hx => Finset.mem_inter.mpr
        ⟨hab (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩)
    · exact Or.inr (Or.inl (fun x hx => Finset.mem_inter.mpr
        ⟨hba (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩))
    · right; right
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hx).1
        (Finset.mem_inter.mp hy).1

theorem restriction_display {U S : Finset ℕ} {H : Finset (Finset ℕ)}
    (hSU : S ⊆ U) (t : Triplet) :
    Displays S (restrict H S) t ↔ support t ⊆ S ∧ Displays U H t := by
  classical
  constructor
  · rintro ⟨htS, C, hC, hl, hr, ho⟩
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC).1
    refine ⟨htS, Finset.Subset.trans htS hSU, A, hA,
      (Finset.mem_inter.mp hl).1, (Finset.mem_inter.mp hr).1, ?_⟩
    intro hout
    apply ho
    exact Finset.mem_inter.mpr ⟨hout, htS (by simp [support])⟩
  · rintro ⟨htS, htU, A, hA, hl, hr, ho⟩
    have hlS : t.left ∈ S := htS (by simp [support])
    have hrS : t.right ∈ S := htS (by simp [support])
    refine ⟨htS, A ∩ S, ?_, Finset.mem_inter.mpr ⟨hl, hlS⟩,
      Finset.mem_inter.mpr ⟨hr, hrS⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨A, hA, rfl⟩,
        ⟨t.left, Finset.mem_inter.mpr ⟨hl, hlS⟩⟩⟩
    · exact fun h => ho (Finset.mem_inter.mp h).1

theorem complete_tree {S : Finset ℕ} {F : Finset (Finset ℕ)}
    (hS : S.Nonempty) (hF : ∀ C ∈ F, C.Nonempty ∧ C ⊆ S)
    (hlam : Laminar F) : TreeOn S (complete S F) := by
  classical
  have member : ∀ C ∈ complete S F, C = S ∨ C ∈ F ∨ ∃ x ∈ S, C = {x} := by
    intro C hC
    rcases Finset.mem_insert.mp hC with h | h
    · exact Or.inl h
    · rcases Finset.mem_union.mp h with h | h
      · exact Or.inr (Or.inl h)
      · obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp h
        exact Or.inr (Or.inr ⟨x, hx, heq.symm⟩)
  have sub : ∀ C ∈ complete S F, C.Nonempty ∧ C ⊆ S := by
    intro C hC
    rcases member C hC with rfl | h | ⟨x, hx, rfl⟩
    · exact ⟨hS, Finset.Subset.refl _⟩
    · exact hF C h
    · exact ⟨Finset.singleton_nonempty x, Finset.singleton_subset_iff.mpr hx⟩
  have single : ∀ (x : ℕ) (B : Finset ℕ),
      {x} ⊆ B ∨ B ⊆ {x} ∨ Disjoint ({x} : Finset ℕ) B := by
    intro x B
    by_cases hx : x ∈ B
    · exact Or.inl (Finset.singleton_subset_iff.mpr hx)
    · exact Or.inr (Or.inr (Finset.disjoint_singleton_left.mpr hx))
  refine ⟨hS, by simp [complete], ?_, sub, ?_⟩
  · intro x hx
    simp only [complete, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
  · intro A hA B hB
    rcases member A hA with rfl | ha | ⟨x, hx, rfl⟩
    · exact Or.inr (Or.inl (sub B hB).2)
    · rcases member B hB with rfl | hb | ⟨y, hy, rfl⟩
      · exact Or.inl (hF A ha).2
      · exact hlam A ha B hb
      · rcases single y A with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h.symm)
    · exact single x B

theorem caterpillar_tree {S : Finset ℕ} (hS : S.Nonempty) :
    TreeOn S (caterpillar S) := by
  classical
  apply complete_tree hS
  · intro C hC
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨⟨j, Finset.mem_filter.mpr ⟨hj, le_rfl⟩⟩, Finset.filter_subset _ _⟩
  · intro A hA B hB
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB
    rcases le_total i j with hij | hji
    · right; left
      intro x hx
      obtain ⟨hxS, hjx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxS, le_trans hij hjx⟩
    · left
      intro x hx
      obtain ⟨hxS, hix⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxS, le_trans hji hix⟩

theorem caterpillar_display {S : Finset ℕ} {a b c : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a < b) (hbc : b < c) :
    Displays S (caterpillar S) ⟨b, c, a⟩ := by
  classical
  refine ⟨?_, S.filter (fun x => b ≤ x), ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [support, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · apply Finset.mem_insert.mpr
    right
    apply Finset.mem_union.mpr
    left
    exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
  · exact Finset.mem_filter.mpr ⟨hb, le_rfl⟩
  · exact Finset.mem_filter.mpr ⟨hc, le_of_lt hbc⟩
  · intro h
    exact (not_le_of_gt hab) (Finset.mem_filter.mp h).2

theorem score_le_mass {ι : Type*} (I : Finset ι) (t : ι → Triplet)
    (w : ι → ℚ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (S : Finset ℕ) (H : Finset (Finset ℕ)) :
    score I t w S H ≤ mass I t w S := by
  classical
  unfold score mass
  apply Finset.sum_le_sum
  intro i hi
  by_cases hd : Displays S H (t i)
  · simp [hd, hd.1]
  · simp only [hd, if_false]
    split_ifs
    · exact hw i hi
    · exact le_rfl

theorem compatible_restriction_score {ι : Type*} (I : Finset ι)
    (t : ι → Triplet) (w : ι → ℚ) {U S : Finset ℕ}
    {H : Finset (Finset ℕ)} (hcompat : Compatible I t U H) (hSU : S ⊆ U) :
    score I t w S (restrict H S) = mass I t w S := by
  classical
  unfold score mass
  apply Finset.sum_congr rfl
  intro i hi
  have hd : Displays S (restrict H S) (t i) ↔ support (t i) ⊆ S := by
    rw [restriction_display hSU]
    exact and_iff_left (hcompat.2 i hi).2
  simp only [hd]

theorem compatible_budget_threshold {ι : Type*} (I : Finset ι)
    (t : ι → Triplet) (w : ι → ℚ) (hw : ∀ i ∈ I, 0 ≤ w i)
    {U : Finset ℕ} {H : Finset (Finset ℕ)} (hcompat : Compatible I t U H)
    (k : ℕ) (b : ℚ) :
    (∃ S K, BudgetFeasible U k S ∧ TreeOn S K ∧ b ≤ score I t w S K) ↔
    ∃ S, BudgetFeasible U k S ∧ b ≤ mass I t w S := by
  constructor
  · rintro ⟨S, K, hS, hK, hb⟩
    exact ⟨S, hS, le_trans hb (score_le_mass I t w hw S K)⟩
  · rintro ⟨S, hS, hb⟩
    refine ⟨S, restrict H S, hS, restriction_tree hcompat.1 hS.2.2 hS.1, ?_⟩
    rw [compatible_restriction_score I t w hcompat hS.1]
    exact hb

theorem compatible_optimizer {ι : Type*} (I : Finset ι)
    (t : ι → Triplet) (w : ι → ℚ) (hw : ∀ i ∈ I, 0 ≤ w i)
    {U S : Finset ℕ} {H : Finset (Finset ℕ)}
    (hcompat : Compatible I t U H) (k : ℕ) (hS : BudgetFeasible U k S)
    (hmax : ∀ A, BudgetFeasible U k A → mass I t w A ≤ mass I t w S) :
    TreeOn S (restrict H S) ∧
    ∀ A K, BudgetFeasible U k A → TreeOn A K →
      score I t w A K ≤ score I t w S (restrict H S) := by
  refine ⟨restriction_tree hcompat.1 hS.2.2 hS.1, ?_⟩
  intro A K hA hK
  rw [compatible_restriction_score I t w hcompat hS.1]
  exact le_trans (score_le_mass I t w hw A K) (hmax A hA)

theorem hypergraph_realization {ι : Type*} (I : Finset ι)
    (a b c : ι → ℕ) (U : Finset ℕ) (hU : U.Nonempty)
    (hlabels : ∀ i ∈ I, a i ∈ U ∧ b i ∈ U ∧ c i ∈ U)
    (horder : ∀ i ∈ I, a i < b i ∧ b i < c i) :
    Compatible I (fun i => ⟨b i, c i, a i⟩) U (caterpillar U) := by
  refine ⟨caterpillar_tree hU, ?_⟩
  intro i hi
  obtain ⟨ha, hb, hc⟩ := hlabels i hi
  obtain ⟨hab, hbc⟩ := horder i hi
  refine ⟨⟨ne_of_lt hbc, ne_of_gt hab, ne_of_gt (lt_trans hab hbc)⟩, ?_⟩
  exact caterpillar_display ha hb hc hab hbc

theorem oriented_support (a b c : ℕ) :
    support (⟨b, c, a⟩ : Triplet) = ({a, b, c} : Finset ℕ) := by
  ext x
  simp only [support, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem support_unique {t u : Triplet} (h : support t ≠ support u) : t ≠ u := by
  intro heq
  exact h (congrArg support heq)

theorem orientation_mass {ι : Type*} (I : Finset ι) (a b c : ι → ℕ)
    (w : ι → ℚ) (S : Finset ℕ) :
    mass I (fun i => ⟨b i, c i, a i⟩) w S =
      hyperMass I (fun i => {a i, b i, c i}) w S := by
  classical
  unfold mass hyperMass
  apply Finset.sum_congr rfl
  intro i hi
  rw [oriented_support]

theorem weighted_transfer {ι : Type*} (I : Finset ι) (t : ι → Triplet)
    (w : ι → ℚ) {U S A : Finset ℕ} {H : Finset (Finset ℕ)}
    (hcompat : Compatible I t U H) (hSU : S ⊆ U)
    (r : ℚ) (happrox : r * mass I t w A ≤ mass I t w S) :
    r * mass I t w A ≤ score I t w S (restrict H S) := by
  rw [compatible_restriction_score I t w hcompat hSU]
  exact happrox

theorem mem_lift_succ (V : Finset ℕ) (v : ℕ) : v + 1 ∈ lift V ↔ v ∈ V := by
  simp [lift, Nat.succ_eq_add_one]

theorem lift_card (V : Finset ℕ) : (lift V).card = V.card + 1 := by
  classical
  have hzero : 0 ∉ V.image Nat.succ := by simp
  rw [lift, Finset.card_insert_of_notMem hzero,
    Finset.card_image_of_injective V Nat.succ_injective]

theorem pair_proper {p : ℕ × ℕ} (hp : p.1 ≠ p.2) : Proper (PairTriplet p) := by
  dsimp [Proper, PairTriplet]
  omega

theorem pair_support_lift (p : ℕ × ℕ) (V : Finset ℕ) :
    support (PairTriplet p) ⊆ lift V ↔ p.1 ∈ V ∧ p.2 ∈ V := by
  simp [support, PairTriplet, Finset.insert_subset_iff,
    Finset.singleton_subset_iff, mem_lift_succ, lift]

theorem outgroup_mass (E : Finset (ℕ × ℕ)) (w : (ℕ × ℕ) → ℚ)
    (V : Finset ℕ) : mass E PairTriplet w (lift V) = edgeMass E w V := by
  classical
  unfold mass edgeMass
  apply Finset.sum_congr rfl
  intro p hp
  simp only [pair_support_lift]

theorem absent_outgroup_zero (E : Finset (ℕ × ℕ)) (w : (ℕ × ℕ) → ℚ)
    (S : Finset ℕ) (hzero : 0 ∉ S) : mass E PairTriplet w S = 0 := by
  classical
  unfold mass
  apply Finset.sum_eq_zero
  intro p hp
  have hnot : ¬support (PairTriplet p) ⊆ S := by
    intro h
    apply hzero
    exact h (by simp [support, PairTriplet])
  simp [hnot]

theorem lift_unlift {S : Finset ℕ} (hzero : 0 ∈ S) : lift (unlift S) = S := by
  classical
  ext x
  by_cases hx : x = 0
  · subst x
    simp [lift, hzero]
  · constructor
    · intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact False.elim (hx h)
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
        have hzS : z ∈ S := (Finset.mem_erase.mp hz).2
        convert hzS using 2
        exact Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hz0)
    · intro h
      apply Finset.mem_insert.mpr
      right
      apply Finset.mem_image.mpr
      refine ⟨x.pred, ?_, Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hx)⟩
      apply Finset.mem_image.mpr
      exact ⟨x, Finset.mem_erase.mpr ⟨hx, h⟩, rfl⟩

theorem unlift_subset {U S : Finset ℕ} (hS : S ⊆ lift U) : unlift S ⊆ U := by
  classical
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  have hyU := hS (Finset.mem_erase.mp hy).2
  rcases Finset.mem_insert.mp hyU with hz | hs
  · exact False.elim ((Finset.mem_erase.mp hy).1 hz)
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hs
    simpa using hz

theorem unlift_card {S : Finset ℕ} (hzero : 0 ∈ S) :
    (unlift S).card + 1 = S.card := by
  rw [← lift_card, lift_unlift hzero]

theorem outgroup_tree {U : Finset ℕ} (hU : U.Nonempty) :
    TreeOn (lift U) (complete (lift U) {U.image Nat.succ}) := by
  classical
  apply complete_tree (by simp [lift])
  · intro C hC
    have heq : C = U.image Nat.succ := Finset.mem_singleton.mp hC
    subst C
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := hU
      exact ⟨Nat.succ x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
    · intro x hx
      exact Finset.mem_insert.mpr (Or.inr hx)
  · intro A hA B hB
    have ha : A = U.image Nat.succ := Finset.mem_singleton.mp hA
    have hb : B = U.image Nat.succ := Finset.mem_singleton.mp hB
    subst A; subst B
    exact Or.inl (Finset.Subset.refl _)

theorem outgroup_compatible (E : Finset (ℕ × ℕ)) (U : Finset ℕ)
    (hU : U.Nonempty) (hE : ∀ p ∈ E, p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≠ p.2) :
    Compatible E PairTriplet (lift U) (complete (lift U) {U.image Nat.succ}) := by
  classical
  refine ⟨outgroup_tree hU, ?_⟩
  intro p hp
  obtain ⟨hl, hr, hne⟩ := hE p hp
  refine ⟨pair_proper hne, (pair_support_lift p U).mpr ⟨hl, hr⟩,
    U.image Nat.succ, ?_, ?_, ?_, ?_⟩
  · simp [complete]
  · exact Finset.mem_image.mpr ⟨p.1, hl, rfl⟩
  · exact Finset.mem_image.mpr ⟨p.2, hr, rfl⟩
  · simp [PairTriplet]

theorem outgroup_positive_threshold (E : Finset (ℕ × ℕ))
    (w : (ℕ × ℕ) → ℚ) (hw : ∀ p ∈ E, 0 ≤ w p)
    (U : Finset ℕ) (hU : U.Nonempty)
    (hE : ∀ p ∈ E, p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≠ p.2)
    (k : ℕ) (b : ℚ) (hb : 0 < b) :
    (∃ S H, BudgetFeasible (lift U) (k + 1) S ∧ TreeOn S H ∧
      b ≤ score E PairTriplet w S H) ↔
    ∃ V, V ⊆ U ∧ V.card = k ∧ b ≤ edgeMass E w V := by
  classical
  rw [compatible_budget_threshold E PairTriplet w hw
    (outgroup_compatible E U hU hE)]
  constructor
  · rintro ⟨S, hS, hscore⟩
    have hzero : 0 ∈ S := by
      by_contra h
      rw [absent_outgroup_zero E w S h] at hscore
      exact (not_le_of_gt hb) hscore
    refine ⟨unlift S, unlift_subset hS.1, ?_, ?_⟩
    · have hcard := unlift_card hzero
      exact Nat.succ.inj (hcard.trans hS.2.1)
    · rw [← outgroup_mass, lift_unlift hzero]
      exact hscore
  · rintro ⟨V, hVU, hcard, hscore⟩
    refine ⟨lift V, ⟨?_, ?_, by simp [lift]⟩, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with hzero | hpos
      · exact Finset.mem_insert.mpr (Or.inl hzero)
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hpos
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨v, hVU hv, rfl⟩))
    · rw [lift_card, hcard]
    · rw [outgroup_mass]
      exact hscore

end LeafBudgetChallenge
