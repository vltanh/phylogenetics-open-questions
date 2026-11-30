import TwoLine.Compression

namespace TwoLine
open Finset
variable {α : Type*} [DecidableEq α] {p q : α → ℕ}

theorem exists_component {A : Finset α} (hp : Function.Injective p)
    (hA : Agreement p q A) (hcard : 2 ≤ A.card) :
    ∃ B : Component p q, B.leaves = A := by
  rcases hA with hs | ⟨P, x, y, hxy, hx, hy, hset, ha, hb⟩
  · omega
  · have hpne : p x ≠ p y := fun he => hxy (hp he)
    rcases lt_or_gt_of_ne hpne with hlt | hgt
    · refine ⟨⟨P, x, y, hxy, hx, hy, hlt, ha, hb⟩, ?_⟩
      exact hset.symm
    · have hbs : Before p q P y x := by
        intro z hz
        obtain ⟨h1, h2, h3, h4⟩ := hb z hz
        exact ⟨h2, h1, h4, h3⟩
      refine ⟨⟨P, y, x, Ne.symm hxy, hy, hx, hgt, ha, hbs⟩, ?_⟩
      simp only [Component.leaves]
      exact (insert_comm y x P).trans hset.symm

theorem positive_rank {rho x : α} (hp : Function.Injective p)
    (hr : p rho = 0) (hx : x ≠ rho) : 0 < p x := by
  by_contra h
  have he : p x = 0 := Nat.eq_zero_of_not_pos h
  exact hx (hp (he.trans hr.symm))

noncomputable def Component.adjoinRoot (B : Component p q) (rho : α)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hrp : p rho = 0) (hrq : q rho = 0) (hr : rho ∉ B.leaves) : Component p q := by
  have hrl : rho ≠ B.low := by
    intro h
    subst rho
    exact hr (by simp [Component.leaves])
  have hrh : rho ≠ B.high := by
    intro h
    subst rho
    exact hr (by simp [Component.leaves])
  have hrs : rho ∉ B.stem := by
    intro h
    exact hr (by simp [Component.leaves, h])
  refine ⟨insert rho B.stem, B.low, B.high, B.tips_ne, ?_, ?_, B.tips_order, ?_, ?_⟩
  · simp [B.low_fresh, Ne.symm hrl]
  · simp [B.high_fresh, Ne.symm hrh]
  · intro x hx y hy
    rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
    · simp
    · have hne : y ≠ rho := by intro he; subst y; exact hrs hy
      have hl := positive_rank hp hrp hne
      have hq' := positive_rank hq hrq hne
      simpa [hrp, hrq] using (iff_of_true hl hq')
    · have hne : x ≠ rho := by intro he; subst x; exact hrs hx
      have hl := positive_rank hp hrp hne
      have hq' := positive_rank hq hrq hne
      simp [hrp, hrq]
    · exact B.stem_aligned x hx y hy
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · have hpl := positive_rank hp hrp (Ne.symm hrl)
      have hph := positive_rank hp hrp (Ne.symm hrh)
      have hql := positive_rank hq hrq (Ne.symm hrl)
      have hqh := positive_rank hq hrq (Ne.symm hrh)
      simpa only [hrp, hrq] using ⟨hpl, hph, hql, hqh⟩
    · exact B.stem_before z hz

theorem Component.adjoinRoot_leaves (B : Component p q) (rho : α)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hrp : p rho = 0) (hrq : q rho = 0) (hr : rho ∉ B.leaves) :
    (B.adjoinRoot rho hp hq hrp hrq hr).leaves = insert rho B.leaves := by
  ext z
  simp only [Component.adjoinRoot, Component.leaves, mem_insert]
  tauto

/-- The root-containing agreement component and all omitted leaves as singleton
components form a literal AAF. Only one spine interval is nonempty. -/
noncomputable def singletonForest (U : Finset α) (cap : ℕ) (B : Component p q)
    (hBU : B.leaves ⊆ U) : SpineForest p q U cap 1 where
  block := fun _ => B
  singles := U \ B.leaves
  leftLo := fun _ => 0
  rightLo := fun _ => 0
  leftHi := fun _ => B.leaves.sup p
  rightHi := fun _ => B.leaves.sup q
  left_bounds := by intro i x hx; exact ⟨Nat.zero_le _, le_sup hx⟩
  right_bounds := by intro i x hx; exact ⟨Nat.zero_le _, le_sup hx⟩
  left_nonempty := by intro i; exact Nat.zero_le _
  right_nonempty := by intro i; exact Nat.zero_le _
  left_root_bound := by intro i; exact Nat.zero_le _
  right_root_bound := by intro i; exact Nat.zero_le _
  left_order := by
    intro i j hij
    have he : i = j := Subsingleton.elim _ _
    subst j
    exact False.elim ((lt_irrefl i) hij)
  left_disjoint := by
    intro i j hne
    exact False.elim (hne (Subsingleton.elim _ _))
  right_disjoint := by
    intro i j hne
    exact False.elim (hne (Subsingleton.elim _ _))
  no_two_cycle := by
    intro i j hij
    simp
  block_disjoint := by
    intro i j hne
    exact False.elim (hne (Subsingleton.elim _ _))
  singles_disjoint := by intro i; exact sdiff_disjoint
  cover := by
    ext z
    constructor
    · intro hz
      by_cases hb : z ∈ B.leaves
      · exact mem_union_right _ (mem_biUnion.mpr ⟨0, mem_univ _, hb⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hz, hb⟩)
    · intro hz
      rcases mem_union.mp hz with hs | hb
      · exact (mem_sdiff.mp hs).1
      · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hb
        exact hBU hi
  components_positive := by omega

theorem singletonForest_cost (U : Finset α) (cap : ℕ) (B : Component p q)
    (hBU : B.leaves ⊆ U) :
    (singletonForest U cap B hBU).cost = U.card - B.leaves.card := by
  simp only [SpineForest.cost, SpineForest.components, singletonForest]
  rw [card_sdiff_of_subset hBU]
  omega

theorem mast_attained (U : Finset α) :
    ∃ A : Finset α, A ⊆ U ∧ Agreement p q A ∧ A.card = Mast p q U := by
  classical
  let C := U.powerset.filter (Agreement p q)
  have hC : C.Nonempty := by
    refine ⟨∅, ?_⟩
    simp only [C, mem_filter, mem_powerset]
    exact ⟨empty_subset _, Or.inl (by simp)⟩
  obtain ⟨A, hA, he⟩ := exists_mem_eq_sup C hC Finset.card
  obtain ⟨hAU, ha⟩ := mem_filter.mp hA
  exact ⟨A, mem_powerset.mp hAU, ha, he.symm⟩

theorem two_le_mast (U : Finset α) (hU : 2 ≤ U.card) : 2 ≤ Mast p q U := by
  obtain ⟨x, y, hx, hy, hxy⟩ := one_lt_card_iff.mp (by omega : 1 < U.card)
  have hs : ({x, y} : Finset α) ⊆ U := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have ha : Agreement p q ({x, y} : Finset α) := by
    right
    refine ⟨∅, x, y, hxy, by simp, by simp, rfl, ?_, ?_⟩
    · intro z hz; simp at hz
    · intro z hz; simp at hz
  have h := agreement_card_le_mast hs ha
  simpa [hxy] using h

/-- Exact minimum over the literal AAF certificates; the number of real leaves
is U.card-1. This is the formal core of the network corollary. -/
theorem two_line_optimum (U : Finset α) (rho : α) (cap : ℕ)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hrp : p rho = 0) (hrq : q rho = 0) (hrU : rho ∈ U)
    (hU : 2 ≤ (U.erase rho).card) :
    (∃ F : SpineForest p q U cap 1,
      F.cost = U.card - 1 - Mast p q (U.erase rho)) ∧
    (∀ k, ∀ F : SpineForest p q U cap k,
      U.card - 1 - Mast p q (U.erase rho) ≤ F.cost) := by
  constructor
  · obtain ⟨A, hAU, hA, hsize⟩ := mast_attained (p := p) (q := q) (U.erase rho)
    have hA2 : 2 ≤ A.card := by
      have hm := two_le_mast (p := p) (q := q) (U.erase rho) hU
      omega
    obtain ⟨B, hB⟩ := exists_component hp hA hA2
    have hrB : rho ∉ B.leaves := by
      intro h
      have hh := hAU (hB ▸ h)
      exact (mem_erase.mp hh).1 rfl
    let C := B.adjoinRoot rho hp hq hrp hrq hrB
    have hC : C.leaves = insert rho A := by
      dsimp [C]
      rw [Component.adjoinRoot_leaves, hB]
    have hCU : C.leaves ⊆ U := by
      rw [hC]
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hrU
      · exact mem_of_mem_erase (hAU hx)
    refine ⟨singletonForest U cap C hCU, ?_⟩
    rw [singletonForest_cost, hC]
    have hrA : rho ∉ A := by
      intro h
      exact (mem_erase.mp (hAU h)).1 rfl
    rw [card_insert_of_notMem hrA, hsize]
    omega
  · intro k F
    exact forest_cost_lower_bound hrp F

theorem mast_singleton (x : α) : Mast p q ({x} : Finset α) = 1 := by
  obtain ⟨A, hAU, _, hsize⟩ := mast_attained (p := p) (q := q) ({x} : Finset α)
  have hle : A.card ≤ 1 := by simpa only [card_singleton] using card_le_card hAU
  have ha : Agreement p q ({x} : Finset α) := Or.inl (by simp)
  have hge : 1 ≤ Mast p q ({x} : Finset α) := by
    simpa only [card_singleton] using
      (agreement_card_le_mast (p := p) (q := q) (A := ({x} : Finset α))
        (U := ({x} : Finset α)) (by intro z hz; exact hz) ha)
  omega

/-- The remaining one-real-taxon case: the root marker and that taxon form
one component, attaining cost zero. Every other certificate has nonnegative cost. -/
theorem singleton_two_line_optimum (rho x : α) (cap : ℕ)
    (hp : Function.Injective p) (hrp : p rho = 0) (hne : rho ≠ x) :
    (∃ F : SpineForest p q ({rho, x} : Finset α) cap 1, F.cost = 0) ∧
    Mast p q ({x} : Finset α) = 1 ∧
    (∀ k, ∀ F : SpineForest p q ({rho, x} : Finset α) cap k, 0 ≤ F.cost) := by
  let B : Component p q := {
    stem := ∅
    low := rho
    high := x
    tips_ne := hne
    low_fresh := by simp
    high_fresh := by simp
    tips_order := by
      have hx := positive_rank hp hrp (Ne.symm hne)
      simpa only [hrp] using hx
    stem_aligned := by intro z hz; simp at hz
    stem_before := by intro z hz; simp at hz
  }
  have hB : B.leaves = ({rho, x} : Finset α) := rfl
  have hBU : B.leaves ⊆ ({rho, x} : Finset α) := by
    intro z hz
    simpa only [hB] using hz
  refine ⟨⟨singletonForest ({rho, x} : Finset α) cap B hBU, ?_⟩,
    mast_singleton (p := p) (q := q) x, ?_⟩
  · simp only [singletonForest_cost, hB, Nat.sub_self]
  · intro k F
    exact Nat.zero_le _

end TwoLine
