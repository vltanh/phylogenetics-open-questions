module

public import Discordance.Rates
public import Mathlib.Tactic.Choose

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Classical

namespace Discordance.Proof

variable {I K J : Type*}

lemma single_cost (a : I → J → ℝ) (i : I) : integratedCost a {i} = a i := by
  funext j
  simp [integratedCost]

lemma distinct_cost {a : I → J → ℝ} (h : Function.Injective (node (survival a))) :
    Function.Injective (integratedCost a) := by
  intro U V he
  apply h
  rw [node_cost, node_cost, he]

lemma distinct_single {a : I → J → ℝ} (h : Function.Injective (integratedCost a)) :
    Function.Injective a := by
  intro i j he
  apply singleton_inj.mp
  apply h
  rw [single_cost, single_cost, he]

variable [Fintype J]

lemma cost_pos {a : I → J → ℝ} (ha : ∀ i j, 0 ≤ a i j)
    (h : Function.Injective (integratedCost a)) (i : I) : 0 < ∑ j, a i j := by
  refine (sum_nonneg fun j _ => ha i j).lt_of_ne ?_
  intro hz
  have hv := (sum_eq_zero_iff_of_nonneg (fun j _ => ha i j)).mp hz.symm
  have he : integratedCost a {i} = integratedCost a ∅ := by
    rw [single_cost]
    ext j
    simp [hv j (mem_univ _), integratedCost]
  exact (singleton_nonempty i).ne_empty (h he)

lemma smaller_missing (a : I → J → ℝ) (b : K → J → ℝ)
    (ha : Function.Injective (integratedCost a)) (hb : Function.Injective (integratedCost b))
    (hp : ∀ k j, 0 ≤ b k j) (he : Set.range (integratedCost a) = Set.range (integratedCost b))
    (i : I) (hi : a i ∉ Set.range b) :
    ∃ k, b k ∉ Set.range a ∧ (∑ j, b k j) < ∑ j, a i j := by
  have hi' : a i ∈ Set.range (integratedCost b) := he ▸
    (show a i ∈ Set.range (integratedCost a) from ⟨{i}, single_cost a i⟩)
  obtain ⟨S, hs⟩ := hi'
  have hm : ∃ k ∈ S, b k ∉ Set.range a := by
    by_contra! hh
    let _ : Nonempty I := ⟨i⟩
    choose! f hf using (show ∀ k ∈ S, ∃ l, a l = b k from hh)
    have inj : Set.InjOn f ↑S := by
      intro k hk l hl hkl
      exact distinct_single hb ((hf k hk).symm.trans ((congrArg a hkl).trans (hf l hl)))
    have him : S.image f = {i} := by
      apply ha
      rw [single_cost, ← hs]
      ext j
      unfold integratedCost
      rw [sum_image inj]
      exact sum_congr rfl fun k hk => congrFun (hf k hk) j
    have hc := card_image_of_injOn inj
    rw [him, card_singleton] at hc
    obtain ⟨k, rfl⟩ := card_eq_one.mp hc.symm
    exact hi ⟨k, (single_cost _ _).symm.trans hs⟩
  obtain ⟨k, hk, hk'⟩ := hm
  refine ⟨k, hk', ?_⟩
  have hne : S.erase k ≠ ∅ := by
    intro hz
    rcases (erase_eq_empty_iff _ _).mp hz with he₀ | he₁
    · simp [he₀] at hk
    · rw [he₁, single_cost] at hs
      exact hi ⟨k, hs⟩
  have hpos := sum_pos (s := S.erase k) (fun l _ => cost_pos hp hb l)
    (ne_empty_iff_nonempty.mp hne)
  rw [← hs]
  unfold integratedCost
  rw [sum_comm, ← sum_erase_add _ _ hk]
  exact lt_add_of_pos_left _ hpos

variable [Fintype I] [Fintype K]

/-- `lem:recoverweights` The set of distinct subset costs determines all individual cost vectors. -/
theorem recover_costs (a : I → J → ℝ) (b : K → J → ℝ)
    (ha : Function.Injective (integratedCost a)) (hb : Function.Injective (integratedCost b))
    (h₁ : ∀ i j, 0 ≤ a i j) (h₂ : ∀ k j, 0 ≤ b k j)
    (he : Set.range (integratedCost a) = Set.range (integratedCost b))
    :
    ∃ e : I ≃ K, ∀ i, a i = b (e i) := by
  have hm : univ.image (integratedCost a) = univ.image (integratedCost b) := by
    ext u
    simpa [Set.mem_range] using Set.ext_iff.mp he u
  have hc : Fintype.card I = Fintype.card K := by
    apply Nat.pow_right_injective (a := 2) le_rfl
    simpa [card_image_of_injective _ ha, card_image_of_injective _ hb, Fintype.card_finset] using
      congrArg Finset.card hm
  have hall (i : I) : ∃ k, b k = a i := by
    change a i ∈ Set.range b
    by_contra hn
    let U := univ.filter fun i => a i ∉ Set.range b
    have hu : U.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hn⟩⟩
    obtain ⟨i₀, hi, hmin⟩ := exists_min_image U (fun l => ∑ j, a l j) hu
    obtain ⟨k, hk, hlt⟩ := smaller_missing a b ha hb h₂ he i₀ (mem_filter.mp hi).2
    obtain ⟨l, hl, hlt'⟩ := smaller_missing b a hb ha h₁ he.symm k hk
    exact (not_lt_of_ge (hmin l (mem_filter.mpr ⟨mem_univ _, hl⟩))) (hlt'.trans hlt)
  choose f hf using hall
  have inj : Function.Injective f := by
    intro i j hij
    exact distinct_single ha ((hf i).symm.trans ((congrArg b hij).trans (hf j)))
  exact ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, hc⟩),
    fun i => (hf i).symm⟩

end Discordance.Proof
