module

public import ParsimonyMatching.Defs

@[expose] public noncomputable section

open ParsimonyMatching Finset

namespace ParsimonyMatchingProof

lemma coverage {X : Type} [Fintype X] [DecidableEq X] (panels : Finset (Finset X)) (weight : Finset X → ℚ) :
    (∑ p ∈ panels, weight p * (p.card : ℚ)) =
      ∑ x : X, ∑ p ∈ panels, if x ∈ p then weight p else 0 := by
  rw [sum_comm (s := (univ : Finset X))]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_filter,show univ.filter (· ∈ p) = p by ext; simp,sum_const,nsmul_eq_mul,mul_comm]

/-- `thm:panel` Fractional packing bound for star-shaped site conflicts. -/
theorem fractional_panel_upper {X : Type} [Fintype X] [DecidableEq X]
    (panels : Finset (Finset X))
    (k : ℕ) (weight : Finset X → ℚ) (hk : 1 ≤ k)
    (hs : ∀ p ∈ panels, 1 ≤ p.card ∧ p.card ≤ k)
    (hw : ∀ p ∈ panels, 0 ≤ weight p)
    (hc : ∀ x : X, (∑ p ∈ panels, if x ∈ p then weight p else 0) ≤ 1) :
    (Fintype.card X : ℚ) + ∑ p ∈ panels, weight p * ((p.card : ℚ) - 1) ≤
      2 * (Fintype.card X : ℚ) - (Fintype.card X : ℚ) / k := by
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have he : 0 ≤ 1 - 1 / (k : ℚ) := sub_nonneg.mpr (div_le_one_of_le₀ hk' (by positivity))
  have hw' : (∑ p ∈ panels, weight p * (p.card : ℚ)) ≤ (Fintype.card X : ℚ) := by
    rw [coverage]
    simpa using sum_le_sum (s := univ) (fun x _ => hc x)
  calc
    _ ≤ (Fintype.card X : ℚ) + ∑ p ∈ panels, weight p * (p.card : ℚ) * (1 - 1 / (k : ℚ)) := by
      refine add_le_add le_rfl (sum_le_sum fun p hp => ?_)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hw _ hp)
      have hle : (p.card : ℚ) / k ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast (hs p hp).2) (by positivity)
      rw [mul_sub,mul_one,mul_one_div]
      linarith
    _ ≤ (Fintype.card X : ℚ) + Fintype.card X * (1 - 1 / (k : ℚ)) := by
      rw [← sum_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hw' he)
    _ = _ := by ring

lemma coverage_exact {X : Type} [Fintype X] [DecidableEq X] (x : X) (k : ℕ) (hk : 1 ≤ k) :
    (((univ : Finset X).powersetCard k).filter (x ∈ ·)).card =
      Nat.choose (Fintype.card X - 1) (k-1) := by
  let a := ((univ : Finset X).erase x).powersetCard (k-1)
  have he : (((univ : Finset X).powersetCard k).filter (x ∈ ·)) = a.image (insert x) := by
    ext p; rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hp,hx⟩
      refine ⟨p.erase x,mem_powersetCard.mpr ⟨erase_subset_erase _ (subset_univ _),?_⟩,
        insert_erase hx⟩
      rw [card_erase_of_mem hx,(mem_powersetCard.mp hp).2]
    rintro ⟨t,ht,rfl⟩
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    have hn : x ∉ t := fun hx => (mem_erase.mp (hs hx)).1 rfl
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,mem_insert_self ..⟩
    rw [card_insert_of_notMem hn]; omega
  have hinj : Set.InjOn (insert x) (a : Set (Finset X)) := by
    intro s hs t ht h
    have hn {u : Finset X} (hu : u ∈ a) : x ∉ u :=
      fun hx => (mem_erase.mp ((mem_powersetCard.mp hu).1 hx)).1 rfl
    simpa only [erase_insert (hn hs),erase_insert (hn ht)] using
      congrArg (fun u : Finset X => u.erase x) h
  rw [he,card_image_of_injOn hinj]
  simp [a]

/-- `thm:panel` Uniform weights on all panels of the prescribed size attain the bound. -/
theorem fractional_panel_attainment {X : Type} [Fintype X] [DecidableEq X]
    (k : ℕ) (hk : 1 ≤ k)
    (hn : k ≤ Fintype.card X) :
    let panels := (Finset.univ : Finset X).powersetCard k
    let weight : ℚ := 1 / (Nat.choose (Fintype.card X - 1) (k - 1) : ℚ)
    (∀ x : X, (∑ p ∈ panels, if x ∈ p then weight else 0) ≤ 1) ∧
      (Fintype.card X : ℚ) + ∑ p ∈ panels, weight * ((p.card : ℚ) - 1) =
        2 * (Fintype.card X : ℚ) - (Fintype.card X : ℚ) / k := by
  intro panels weight
  have hchoose : (0 : ℚ) < Nat.choose (Fintype.card X - 1) (k - 1) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hn 1)
  have he (x : X) : (∑ p ∈ panels, if x ∈ p then weight else 0) = 1 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    unfold panels weight
    rw [coverage_exact _ _ hk,mul_one_div,div_self hchoose.ne']
  refine ⟨fun x => (he x).le,?_⟩
  have htot : (∑ p ∈ panels, weight * (p.card : ℚ)) = (Fintype.card X : ℚ) := by
    rw [coverage panels (fun _ => weight)]
    simp [he]
  calc
    _ = (Fintype.card X : ℚ) + ∑ p ∈ panels, weight * (p.card : ℚ) * (1 - 1 / (k : ℚ)) := by
      refine congrArg _ (sum_congr rfl fun p hp => ?_)
      have hpos : 0 < (k : ℚ) := by exact_mod_cast hk
      rw [(mem_powersetCard.mp hp).2]
      field_simp
    _ = _ := by rw [← sum_mul,htot]; ring

end ParsimonyMatchingProof
