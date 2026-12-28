import DivergingKmers.FiniteLaw

noncomputable section
open scoped BigOperators symmDiff
namespace DivergingKmers

@[simp] theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

theorem site_nonnegative (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1)
    (z : Bool × Bool) : 0 ≤ siteWeight ρ z := by
  rcases z with ⟨x,y⟩
  cases x <;> cases y <;> simp [siteWeight,sign] <;> linarith

theorem site_normalized (ρ : ℝ) : ∑ z : Bool × Bool, siteWeight ρ z = 1 := by
  simp [Fintype.sum_prod_type, Fintype.sum_bool, siteWeight, sign]
  ring

def pairIID {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) : FiniteLaw (I → Bool × Bool) where
  weight := iidWeight ρ
  nonnegative := fun z => Finset.prod_nonneg (fun i _ => site_nonnegative ρ hρ0 hρ1 (z i))
  normalized := by
    unfold iidWeight
    rw [← Fintype.prod_sum]
    simp [site_normalized]

theorem character_as_full_product {I : Type*} [Fintype I] [DecidableEq I]
    (F : Finset I) (x : I → Bool) :
    character F x = ∏ i, if i ∈ F then sign (x i) else 1 := by
  simp [character, Fintype.prod_ite_mem]

theorem character_mul {I : Type*} [Fintype I] [DecidableEq I]
    (F G : Finset I) (x : I → Bool) :
    character F x * character G x = character (F ∆ G) x := by
  rw [character_as_full_product, character_as_full_product, character_as_full_product,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hf : i ∈ F <;> by_cases hg : i ∈ G <;>
    cases hxi : x i <;> simp [Finset.mem_symmDiff,hf,hg,sign,hxi]

theorem site_character_sum (ρ : ℝ) (a b : Bool) :
    (∑ z : Bool × Bool, siteWeight ρ z *
      (if a then sign z.1 else 1) * (if b then sign z.2 else 1)) =
      if a = b then (if a then ρ else 1) else 0 := by
  cases a <;> cases b <;>
    simp [Fintype.sum_prod_type, Fintype.sum_bool, siteWeight,sign] <;> ring

theorem iid_character_moment {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) (F G : Finset I) :
    expect (pairIID ρ hρ0 hρ1)
      (fun z => character F (fun i => (z i).1) * character G (fun i => (z i).2)) =
      if F = G then ρ ^ F.card else 0 := by
  classical
  simp only [expect, pairIID, iidWeight, character_as_full_product,
    ← Finset.prod_mul_distrib]
  let site (i : I) (z : Bool × Bool) : ℝ :=
    siteWeight ρ z * ((if i ∈ F then sign z.1 else 1) *
      (if i ∈ G then sign z.2 else 1))
  change (∑ z : I → Bool × Bool, ∏ i, site i (z i)) = _
  rw [← Fintype.prod_sum site]
  unfold site
  have hsite (i : I) :
      (∑ z : Bool × Bool, siteWeight ρ z *
        ((if i ∈ F then sign z.1 else 1) * (if i ∈ G then sign z.2 else 1))) =
        if (i ∈ F ↔ i ∈ G) then (if i ∈ F then ρ else 1) else 0 := by
    simpa [mul_assoc] using site_character_sum ρ (decide (i ∈ F)) (decide (i ∈ G))
  simp_rw [hsite]
  by_cases h : F = G
  · subst G
    simp [Fintype.prod_ite_mem]
  · have hex : ∃ i, ¬(i ∈ F ↔ i ∈ G) := by
      by_contra hn
      apply h
      ext i
      exact of_not_not (fun hi => hn ⟨i,hi⟩)
    rcases hex with ⟨i,hi⟩
    rw [if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

theorem iid_four_character_moment {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) (A B C D : Finset I) :
    expect (pairIID ρ hρ0 hρ1) (fun z =>
      character A (fun i => (z i).1) * character B (fun i => (z i).2) *
      character C (fun i => (z i).1) * character D (fun i => (z i).2)) =
    if A ∆ C = B ∆ D then ρ ^ (A ∆ C).card else 0 := by
  have hfun : (fun z : I → Bool × Bool =>
      character A (fun i => (z i).1) * character B (fun i => (z i).2) *
      character C (fun i => (z i).1) * character D (fun i => (z i).2)) =
      (fun z => character (A ∆ C) (fun i => (z i).1) *
        character (B ∆ D) (fun i => (z i).2)) := by
    funext z
    rw [← character_mul, ← character_mul]
    ring
  rw [hfun]
  exact iid_character_moment ρ hρ0 hρ1 (A ∆ C) (B ∆ D)

end DivergingKmers
