import TwoLine.Attainment

namespace TwoLine
open Finset
variable {α : Type*} [DecidableEq α] {p q : α → ℕ}

def Endpoint (p q : α → ℕ) (P : Finset α) (i : α) : Prop :=
  i ∈ P ∧ ∀ z ∈ P, p z ≤ p i ∧ q z ≤ q i

def TwoLater (p q : α → ℕ) (U : Finset α) (i : α) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧
    p i < p x ∧ p i < p y ∧ q i < q x ∧ q i < q y

noncomputable def PrefixMaximum (p q : α → ℕ) (U : Finset α) : ℕ := by
  classical
  exact (U.powerset.filter (fun P =>
    Aligned p q P ∧ ∃ i, Endpoint p q P i ∧ TwoLater p q U i)).sup Finset.card

theorem eligible_endpoint_extends {U P : Finset α} {i : α}
    (hPU : P ⊆ U) (ha : Aligned p q P) (he : Endpoint p q P i)
    (hl : TwoLater p q U i) :
    ∃ A : Finset α, A ⊆ U ∧ Agreement p q A ∧ A.card = P.card + 2 := by
  obtain ⟨x, hx, y, hy, hxy, hpx, hpy, hqx, hqy⟩ := hl
  have hxf : x ∉ P := by
    intro h
    have hb := (he.2 x h).1
    omega
  have hyf : y ∉ P := by
    intro h
    have hb := (he.2 y h).1
    omega
  have hb : Before p q P x y := by
    intro z hz
    have h := he.2 z hz
    constructor
    · omega
    constructor
    · omega
    constructor <;> omega
  refine ⟨insert x (insert y P), ?_, ?_, ?_⟩
  · intro z hz
    simp only [mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact hx
    · exact hy
    · exact hPU hz
  · exact Or.inr ⟨P, x, y, hxy, hxf, hyf, rfl, ha, hb⟩
  · have hxf' : x ∉ insert y P := by simp [hxy, hxf]
    rw [card_insert_of_notMem hxf', card_insert_of_notMem hyf]
    omega

theorem agreement_has_endpoint {U A : Finset α} (hAU : A ⊆ U)
    (hA : Agreement p q A) (hsize : 2 < A.card) :
    ∃ P : Finset α, P ⊆ U ∧ Aligned p q P ∧
      (∃ i, Endpoint p q P i ∧ TwoLater p q U i) ∧ P.card + 2 = A.card := by
  rcases hA with hsmall | ⟨P, x, y, hxy, hx, hy, hset, ha, hb⟩
  · omega
  · have hx' : x ∉ insert y P := by simp [hxy, hx]
    have hcard : A.card = P.card + 2 := by
      rw [hset, card_insert_of_notMem hx', card_insert_of_notMem hy]
      omega
    have hP : P.Nonempty := card_pos.mp (by omega)
    obtain ⟨i, hi, hmax⟩ := exists_mem_eq_sup P hP p
    have hend : Endpoint p q P i := by
      refine ⟨hi, ?_⟩
      intro z hz
      have hpz : p z ≤ p i := by rw [← hmax]; exact le_sup hz
      have hqz : q z ≤ q i := by
        by_contra hn
        have hq' : q i < q z := Nat.lt_of_not_ge hn
        have hp' := (ha i hi z hz).mpr hq'
        omega
      exact ⟨hpz, hqz⟩
    have hPU : P ⊆ U := by
      intro z hz
      apply hAU
      simp [hset, hz]
    refine ⟨P, hPU, ha, ⟨i, hend, ?_⟩, hcard.symm⟩
    have hxu : x ∈ U := hAU (by simp [hset])
    have hyu : y ∈ U := hAU (by simp [hset])
    exact ⟨x, hxu, y, hyu, hxy, hb i hi⟩

/-- Exact finite score formula used by the O(n log n) LIS implementation. -/
theorem mast_prefix_formula (U : Finset α) (hU : 2 ≤ U.card) :
    Mast p q U = 2 + PrefixMaximum p q U := by
  classical
  apply Nat.le_antisymm
  · obtain ⟨A, hAU, hA, hsize⟩ := mast_attained (p := p) (q := q) U
    by_cases hsmall : A.card ≤ 2
    · omega
    · obtain ⟨P, hPU, ha, he, hc⟩ := agreement_has_endpoint hAU hA (by omega)
      have hle : P.card ≤ PrefixMaximum p q U := by
        apply le_sup
        exact mem_filter.mpr ⟨mem_powerset.mpr hPU, ha, he⟩
      omega
  · let C := U.powerset.filter (fun P =>
      Aligned p q P ∧ ∃ i, Endpoint p q P i ∧ TwoLater p q U i)
    by_cases hC : C.Nonempty
    · obtain ⟨P, hP, hc⟩ := exists_mem_eq_sup C hC Finset.card
      obtain ⟨hPU, ha, i, he, hl⟩ := mem_filter.mp hP
      obtain ⟨A, hAU, hA, hsize⟩ := eligible_endpoint_extends
        (mem_powerset.mp hPU) ha he hl
      have hle := agreement_card_le_mast hAU hA
      change 2 + C.sup Finset.card ≤ Mast p q U
      omega
    · have hempty : C = ∅ := not_nonempty_iff_eq_empty.mp hC
      have hz : PrefixMaximum p q U = 0 := by
        change C.sup Finset.card = 0
        rw [hempty]
        rfl
      rw [hz, add_zero]
      exact two_le_mast U hU

end TwoLine
