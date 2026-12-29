module

public import SixTaxonRoot.PoolDefs

@[expose] public section

noncomputable section
namespace SixTaxonRoot
open Finset

lemma restrict_ok {S : Finset ℕ} (hs : Compatible S) (C : Finset ℕ) :
    Compatible (C ∩ S) :=
  fun a ha b hb => hs a (mem_inter.mp ha).2 b (mem_inter.mp hb).2

lemma small_losses : ∀ i : Fin 3, ∀ L ∈ (losses i).powerset,
    Compatible L → #L ≤ 1 := by decide +kernel

lemma small_across : ∀ i : Fin 3, ∀ R ∈ (acrossPairs i).powerset,
    Compatible R → #R ≤ 2 := by decide +kernel

set_option maxHeartbeats 700000 in
lemma disjoint_across : ∀ i j : Fin 3, i ≠ j → ∀ a ∈ losses j,
    ∀ R ∈ (acrossPairs i).powerset, Compatible (insert a R) → #R ≤ 1 := by
  decide +kernel

lemma pooled_le {S : Finset ℕ} (hs : Compatible S) (i j : Fin 3) :
    pooledScore S i - pooledScore S j ≤ 3 / 2 := by
  by_cases he : i = j
  · simp [he]
    norm_num
  have hl := small_losses j _ (mem_powerset.mpr inter_subset_left) (restrict_ok hs (losses j))
  have hr := small_across i _ (mem_powerset.mpr inter_subset_left) (restrict_ok hs (acrossPairs i))
  have key : #((acrossPairs i) ∩ S) + 2 * #((losses j) ∩ S) ≤ 3 := by
    by_cases h : #((losses j) ∩ S) = 0
    · omega
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    have sub : insert a (acrossPairs i ∩ S) ⊆ S :=
      insert_subset (mem_inter.mp ha).2 inter_subset_right
    have h1 := disjoint_across i j he a (mem_inter.mp ha).1 _
      (mem_powerset.mpr inter_subset_left) (fun b hb c hc => hs b (sub hb) c (sub hc))
    omega
  unfold pooledScore
  have bound : (#((acrossPairs i) ∩ S) : ℝ) + 2 * #((losses j) ∩ S) ≤ 3 := by
    exact_mod_cast key
  linarith [Nat.cast_nonneg (α := ℝ) #((losses i) ∩ S),
    Nat.cast_nonneg (α := ℝ) #((acrossPairs j) ∩ S)]

theorem pooled_range (S : Finset ℕ) (hs : Compatible S) (i j : Fin 3) :
    |pooledScore S i - pooledScore S j| ≤ 3 / 2 :=
  abs_sub_le_iff.mpr ⟨pooled_le hs i j, pooled_le hs j i⟩

theorem pooled_extreme :
    ∃ S : Finset ℕ, Compatible S ∧ pooledScore S 0 - pooledScore S 1 = 3 / 2 := by
  refine ⟨{24, 5, 7}, by decide, ?_⟩
  have e : #(acrossPairs 0 ∩ {24, 5, 7}) = 1 ∧ #(losses 0 ∩ {24, 5, 7}) = 0 ∧
      #(acrossPairs 1 ∩ {24, 5, 7}) = 0 ∧ #(losses 1 ∩ {24, 5, 7}) = 1 := by decide
  norm_num [pooledScore, e.1, e.2.1, e.2.2.1, e.2.2.2]

end SixTaxonRoot
