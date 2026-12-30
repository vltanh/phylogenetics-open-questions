module

public import RTDMosaic.Budget

@[expose] public section

noncomputable section
open Finset

namespace RTDMosaic

variable {A : Type*} [DecidableEq A] {n e : ℕ} {x z y : ℕ → A}

theorem possible_distance (hz : possible n e x z) (hy : possible n e x y) :
    (mismatches n z y).card ≤ 2*e := by
  have sub : mismatches n z y ⊆ mismatches n x z ∪ mismatches n x y := by
    intro i hi
    obtain ⟨hr,he⟩ := mem_filter.mp hi
    by_cases h : x i = z i
    · rw [←h] at he
      exact mem_union_right _ (mem_filter.mpr ⟨hr,he⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,h⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add hz.1 hy.1))

theorem first_label (hz : possible n e x z) (hy : possible n e x y) : z 0 = y 0 := by
  have first (v : ℕ → A) (hv : possible n e x v) (i : ℕ) (hi : i < 2*e+1) :
      v 0 = v i := by
    have := hv.2.1
    apply constant_between n v 0 i (Nat.zero_le i) (by omega)
    intro b hb _ hb'
    have := (hv.2.2.1 b hb).1
    omega
  by_contra hn
  have sub : range (2*e+1) ⊆ mismatches n z y := by
    intro i hi
    have := hz.2.1
    rw [mem_range] at hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      fun he => hn ((first z hz i hi).trans (he.trans (first y hy i hi).symm))⟩
  have := (card_le_card sub).trans (possible_distance hz hy)
  rw [card_range] at this
  omega

theorem aligned_count {d : ℕ} (h : Aligned n z y d) :
    (switches n z).card = (switches n y).card := by
  obtain ⟨f,hm,he,_⟩ := h
  rw [←he,card_image_of_injOn hm.injOn]

/-- `thm:identification` Compatible histories agree on the initial label, switch count and label order. -/
theorem possible_match (n e : ℕ) (x z y : ℕ → A)
    (hz : possible n e x z) (hy : possible n e x y) :
    z 0 = y 0 ∧ (switches n z).card = (switches n y).card ∧ Aligned n z y (2*e) := by
  have h := possible_distance hz hy
  have hc : (switches n z).card = (switches n y).card := by
    rcases le_total (switches n y).card (switches n z).card with hle|hle
    · exact aligned_count (locate n (2*e+1) z y hz.2.2 (by omega) hle)
    · exact (aligned_count (locate n (2*e+1) y z hy.2.2 (Nat.lt_succ_of_le
        (possible_distance hy hz)) hle)).symm
  obtain ⟨f,hm,he,hl,hb⟩ := locate n (2*e+1) z y hz.2.2 (by omega) hc.ge
  exact ⟨first_label hz hy,hc,f,hm,he,hl,hb.trans h⟩

theorem jumpIndex_inj (n : ℕ) (z : ℕ → A) :
    Set.InjOn (jumpIndex n z) (↑(switches n z) : Set ℕ) := by
  apply StrictMonoOn.injOn
  intro a ha b _ hab
  apply card_lt_card
  have sub : ((switches n z).filter fun d => d<a) ⊆
      ((switches n z).filter fun d => d<b) := by
    intro d hd
    exact mem_filter.mpr ⟨(mem_filter.mp hd).1,lt_trans (mem_filter.mp hd).2 hab⟩
  exact (ssubset_iff_of_subset sub).mpr
    ⟨a,mem_filter.mpr ⟨ha,hab⟩,fun hh => lt_irrefl a (mem_filter.mp hh).2⟩

theorem jumpIndex_preserved (f : ℕ → ℕ)
    (hm : StrictMonoOn f (↑(switches n z) : Set ℕ))
    (he : (switches n z).image f = switches n y) {b : ℕ} (hb : b ∈ switches n z) :
    jumpIndex n y (f b) = jumpIndex n z b := by
  have hs : ((switches n y).filter fun d => d < f b) =
      ((switches n z).filter fun d => d < b).image f := by
    rw [←he]
    ext a
    constructor
    · intro h
      obtain ⟨ha,hl⟩ := mem_filter.mp h
      obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,(hm.lt_iff_lt hd hb).mp hl⟩,rfl⟩
    · intro h
      obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      obtain ⟨hd,hl⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨mem_image_of_mem f hd,hm hd hb hl⟩
  rw [jumpIndex,jumpIndex,hs,card_image_of_injOn
    (hm.injOn.mono (show (↑((switches n z).filter fun d => d < b) : Set ℕ) ⊆
      ↑(switches n z) from fun _ h => (mem_filter.mp h).1))]

/-- `thm:radius` The maximum feasible position minus the budget attains the uniform localization radius. -/
theorem radius (n e : ℕ) (x z : ℕ → A) (hz : possible n e x z)
    (b : ℕ) (hb : b ∈ switches n z) :
    estimate n e x (jumpIndex n z b) ≤ b+e ∧ b ≤ estimate n e x (jumpIndex n z b)+e := by
  classical
  have hloc : b ∈ locations n e x (jumpIndex n z b) := by
    rw [locations]
    exact mem_filter.mpr ⟨mem_Icc.mpr ((mem_switches _ _ _).mp hb).1,z,hz,hb,rfl⟩
  have lower : b ≤ (locations n e x (jumpIndex n z b)).sup id := le_sup (f := id) hloc
  have upper : (locations n e x (jumpIndex n z b)).sup id ≤ b+2*e := by
    apply Finset.sup_le
    intro d hd
    rw [locations] at hd
    obtain ⟨y,hy,hd,hi⟩ := (mem_filter.mp hd).2
    obtain ⟨f,hm,he,_,hs⟩ := (possible_match n e x z y hz hy).2.2
    have hf : f b ∈ switches n y := by rw [←he]; exact mem_image_of_mem f hb
    have hid : d = f b := jumpIndex_inj n y hd hf
      (hi.trans (jumpIndex_preserved f hm he hb).symm)
    have h := (single_le_sum (f := fun i => i - f i + (f i - i)) (fun _ _ => Nat.zero_le _) hb).trans hs
    simp only [id_eq,hid]
    omega
  unfold estimate
  omega

end RTDMosaic
