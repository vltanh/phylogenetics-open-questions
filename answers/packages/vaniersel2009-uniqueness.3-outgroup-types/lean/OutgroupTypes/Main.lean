module

public import OutgroupTypes.Defs

@[expose] public section

namespace OutgroupTypes

theorem compatible_iff_coefficients {α ι : Type*} (w : Finset α → α → ℕ)
    (classOf : α → ι) :
    Compatible w classOf ↔ ∃ coefficient : Finset α → ι → ℕ,
      ∀ p : Finset α, p.card = 2 → ∀ c : α, c ∉ p → w p c = coefficient p (classOf c) := by
  classical
  constructor
  · intro h
    let coeff (p : Finset α) (i : ι) : ℕ :=
      if he : ∃ d, d ∉ p ∧ classOf d = i then w p (Classical.choose he) else 0
    refine ⟨coeff, ?_⟩
    intro p hp c hc
    have he : ∃ d, d ∉ p ∧ classOf d = classOf c := ⟨c, hc, rfl⟩
    simp only [coeff, dite_eq_left he]
    exact h p hp c _ hc (Classical.choose_spec he).1 (Classical.choose_spec he).2.symm
  · rintro ⟨coefficient, h⟩ p hp c d hc hd he
    rw [h p hp c hc, h p hp d hd, he]

theorem crossing_eq_profile {α ι : Type*} [DecidableEq ι] [Fintype ι]
    (w : Finset α → α → ℕ) (classOf : α → ι) (coefficient : Finset α → ι → ℕ)
    (h : ∀ p : Finset α, p.card = 2 → ∀ c : α, c ∉ p →
      w p c = coefficient p (classOf c)) (a b : Finset α) (hab : Disjoint a b) :
    crossing w a b = ∑ i, profile classOf b i * pairSum coefficient a i := by
  unfold crossing pairSum
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hpA, hpCard⟩ := Finset.mem_powersetCard.mp hp
  have hterm (c : α) (hc : c ∈ b) : w p c = coefficient p (classOf c) :=
    h p hpCard c (fun hc' => Finset.disjoint_left.mp hab (hpA hc') hc)
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_fiberwise b classOf]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ _c ∈ b.filter (fun c => classOf c = i), coefficient p i :=
      Finset.sum_congr rfl fun c hc => congrArg (coefficient p) (Finset.mem_filter.mp hc).2
    _ = _ := by simp [profile]

theorem split_score_eq_profiles {α ι : Type*} [DecidableEq ι] [Fintype ι]
    (w : Finset α → α → ℕ) (classOf : α → ι) (coefficient : Finset α → ι → ℕ)
    (h : ∀ p : Finset α, p.card = 2 → ∀ c : α, c ∉ p →
      w p c = coefficient p (classOf c)) (a b : Finset α) (hab : Disjoint a b)
    (best : Finset α → ℕ) :
    best a + best b + crossing w a b + crossing w b a =
      best a + (∑ i, profile classOf b i * pairSum coefficient a i) +
      (best b + ∑ i, profile classOf a i * pairSum coefficient b i) := by
  rw [crossing_eq_profile w classOf coefficient h a b hab,
      crossing_eq_profile w classOf coefficient h b a hab.symm]
  ac_rfl

private theorem profile_mass {α ι : Type*} [DecidableEq ι] [Fintype ι]
    (classOf : α → ι) (s : Finset α) :
    ∑ i, profile classOf s i = s.card := by
  simpa [profile] using Finset.sum_card_fiberwise_eq_card_filter s Finset.univ classOf

theorem profiles_of_covered_union_disjoint {α ι : Type*} [DecidableEq α]
    [DecidableEq ι] [Fintype ι] (classOf : α → ι) (a b s : Finset α)
    (hu : a ∪ b = s) (hp : ∀ i, profile classOf a i + profile classOf b i = profile classOf s i) :
    Disjoint a b := by
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl (fun i _ => hp i)
  rw [Finset.sum_add_distrib, profile_mass, profile_mass, profile_mass] at hsum
  have hcard := Finset.card_union_add_card_inter a b
  rw [hu, hsum] at hcard
  exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))

theorem zeta_cover_product {α R : Type*} [DecidableEq α] [Semiring R]
    (f g : Finset α → R) (s : Finset α) :
    zeta (coverProduct f g) s = zeta f s * zeta g s := by
  unfold zeta
  rw [Finset.sum_mul_sum, ← Finset.sum_product s.powerset s.powerset
    (fun ab => f ab.1 * g ab.2)]
  have h maps (hm : maps ∈ s.powerset ×ˢ s.powerset) : maps.1 ∪ maps.2 ∈ s.powerset := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hm
    exact Finset.mem_powerset.mpr (Finset.union_subset_iff.mpr
      ⟨Finset.mem_powerset.mp h₁, Finset.mem_powerset.mp h₂⟩)
  rw [← Finset.sum_fiberwise_of_maps_to h]
  apply Finset.sum_congr rfl
  intro a ha
  unfold coverProduct
  have hsubset := Finset.mem_powerset.mp ha
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,hu⟩
    exact ⟨⟨h₁.trans hsubset, h₂.trans hsubset⟩,hu⟩
  · rintro ⟨_,hu⟩
    exact ⟨Finset.union_subset_iff.mp (le_of_eq hu),hu⟩

theorem zeta_injective {α R : Type*} [DecidableEq α] [AddCancelCommMonoid R] :
    Function.Injective (zeta : (Finset α → R) → (Finset α → R)) := by
  intro f g h
  funext s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hs : s ∈ s.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl s)
    have heq : ∑ a ∈ s.powerset.erase s, f a = ∑ a ∈ s.powerset.erase s, g a := by
      apply Finset.sum_congr rfl
      intro a ha
      obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp ha
      exact ih a (ssubset_of_subset_of_ne (Finset.mem_powerset.mp hsub) hne)
    have htotal := congrFun h s
    unfold zeta at htotal
    rw [← Finset.sum_erase_add _ _ hs, ← Finset.sum_erase_add _ _ hs, heq] at htotal
    exact add_left_cancel htotal

theorem score_digit_bounds {ι : Type*} (candidates : Finset ι)
    (base maximum : ℕ) (scores : ι → ℕ)
    (hbase : candidates.card < base)
    (hmaximum : ∀ i ∈ candidates, scores i ≤ maximum)
    (hattained : ∃ i ∈ candidates, scores i = maximum) :
    base ^ maximum ≤ ∑ i ∈ candidates, base ^ scores i ∧
      (∑ i ∈ candidates, base ^ scores i) < base ^ (maximum + 1) := by
  obtain ⟨i, hi, hscore⟩ := hattained
  have hpos : 0 < base := lt_of_le_of_lt (Nat.zero_le _) hbase
  constructor
  · rw [← hscore]
    exact Finset.single_le_sum (f := fun i => base ^ scores i)
      (fun _ _ => Nat.zero_le _) hi
  · calc
      _ ≤ ∑ _i ∈ candidates, base ^ maximum :=
        Finset.sum_le_sum fun j hj => pow_le_pow_right' hpos (hmaximum j hj)
      _ = candidates.card * base ^ maximum := by simp [Finset.sum_const]
      _ < base * base ^ maximum := Nat.mul_lt_mul_of_pos_right hbase (pow_pos hpos _)
      _ = base ^ (maximum + 1) := by rw [pow_succ, Nat.mul_comm]

end OutgroupTypes
