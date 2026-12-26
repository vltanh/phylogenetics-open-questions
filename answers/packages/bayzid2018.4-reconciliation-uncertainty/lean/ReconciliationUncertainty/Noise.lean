module

public import ReconciliationUncertainty.NoiseDefs

@[expose] public noncomputable section

namespace ReconciliationUncertainty

open ReconciliationUncertainty.Tree Finset

theorem posterior_normalization {α : Type} [DecidableEq α] (p : Finset α → Finset α → ℝ)
    (u I : Finset α → ℝ) (C : Finset α) (splits : Finset (Finset α × Finset α))
    (partition : ∀ e ∈ splits, e.1 ∪ e.2 = C)
    (pos : 0 < I C)
    (inside : I C = u C * ∑ e ∈ splits, p e.1 e.2 * I e.1 * I e.2) :
    (∑ e ∈ splits, posteriorSplit p u I e.1 e.2) = 1 := by
  calc
    _ = (u C * ∑ e ∈ splits, p e.1 e.2 * I e.1 * I e.2) / I C := by
      rw [mul_sum, sum_div]
      apply sum_congr rfl
      intro e he
      rw [posteriorSplit, partition e he]
      ring
    _ = 1 := by rw [← inside, div_self pos.ne']

theorem posterior_nonnegative {α : Type} [DecidableEq α] (p : Finset α → Finset α → ℝ)
    (u I : Finset α → ℝ) (A B : Finset α)
    (prior : 0 ≤ p A B) (evidence : 0 ≤ u (A ∪ B))
    (left : 0 ≤ I A) (right : 0 ≤ I B) (parent : 0 ≤ I (A ∪ B)) :
    0 ≤ posteriorSplit p u I A B := by
  unfold posteriorSplit
  positivity

section

variable {α : Type} [DecidableEq α]

private lemma join_support (a b : Tree α) : support (node a b) = support a ∪ support b := by
  simp [support, leaves]

private lemma clade_join (a b : Tree α) (C : Finset α) :
    C ∈ clades (node a b) ↔ C = support a ∪ support b ∨ C ∈ clades a ∨ C ∈ clades b := by
  simp only [clades, localSplits, leaves, List.map_append, List.map_cons, List.mem_append,
    List.mem_cons]
  tauto

private lemma root_is_clade (G : Tree α) : support G ∈ clades G := by
  cases G with
  | leaf x => simp [support, clades, leaves, localSplits]
  | node a b => exact (clade_join _ _ _).mpr (.inl (join_support _ _))

private lemma clade_info (G : Tree α) (C : Finset α) (h : C ∈ clades G) :
    C.Nonempty ∧ C ⊆ support G := by
  induction G generalizing C with
  | leaf x =>
    have e : C = {x} := by simpa [clades, leaves, localSplits] using h
    simp [e, support, leaves]
  | node a b ha hb =>
    rw [join_support]
    rcases (clade_join a b C).mp h with e | l | r
    · subst C
      exact ⟨(ha _ (root_is_clade a)).1.mono subset_union_left, Subset.rfl⟩
    · exact ⟨(ha _ l).1, (ha _ l).2.trans subset_union_left⟩
    · exact ⟨(hb _ r).1, (hb _ r).2.trans subset_union_right⟩

private lemma clade_product_join (u : Finset α → ℝ) (a b : Tree α)
    (sep : Disjoint (support a) (support b)) :
    (∏ C ∈ (clades (node a b)).toFinset, u C) = u (support a ∪ support b) *
      ((∏ C ∈ (clades a).toFinset, u C) * (∏ C ∈ (clades b).toFinset, u C)) := by
  have hset : (clades (node a b)).toFinset =
      insert (support a ∪ support b) ((clades a).toFinset ∪ (clades b).toFinset) := by
    ext C
    simp [clade_join]
  have apart : Disjoint (clades a).toFinset (clades b).toFinset := by
    rw [disjoint_left]
    intro C l r
    obtain ⟨⟨x, hx⟩, sub⟩ := clade_info a C (List.mem_toFinset.mp l)
    exact disjoint_left.mp sep (sub hx) ((clade_info b C (List.mem_toFinset.mp r)).2 hx)
  have fresh : support a ∪ support b ∉ (clades a).toFinset ∪ (clades b).toFinset := by
    simp only [mem_union, List.mem_toFinset]
    rintro (l | r)
    · obtain ⟨x, hx⟩ := (clade_info b _ (root_is_clade b)).1
      exact disjoint_left.mp sep ((clade_info a _ l).2 (mem_union_right _ hx)) hx
    · obtain ⟨x, hx⟩ := (clade_info a _ (root_is_clade a)).1
      exact disjoint_left.mp sep hx ((clade_info b _ r).2 (mem_union_left _ hx))
  rw [hset, prod_insert fresh, prod_union apart]

private lemma split_product_join (p : Finset α → Finset α → ℝ) (a b : Tree α) :
    splitProduct p (node a b) = p (support a) (support b) * (splitProduct p a * splitProduct p b) := by
  simp [splitProduct, localSplits]

end

theorem posterior_telescope {α : Type} [DecidableEq α] (p : Finset α → Finset α → ℝ)
    (u I : Finset α → ℝ) (G : Tree α) (nd : (leaves G).Nodup)
    (leafValue : ∀ x, I {x} = u {x})
    (pos : ∀ C ∈ clades G, 0 < I C) :
    splitProduct (posteriorSplit p u I) G =
      splitProduct p G * (∏ C ∈ (clades G).toFinset, u C) / I (support G) := by
  induction G with
  | leaf x =>
    have h := pos _ (root_is_clade (leaf x))
    simp [support, leaves] at h
    simp [splitProduct, clades, leaves, localSplits, support, ← leafValue x, div_self h.ne']
  | node a b ha hb =>
    have h : (leaves a).Nodup ∧ (leaves b).Nodup ∧ Disjoint (support a) (support b) := by
      simpa [leaves, List.nodup_append, support, disjoint_iff_ne] using nd
    have left : ∀ C ∈ clades a, 0 < I C :=
      fun C hC => pos C ((clade_join _ _ _).mpr (.inr (.inl hC)))
    have right : ∀ C ∈ clades b, 0 < I C :=
      fun C hC => pos C ((clade_join _ _ _).mpr (.inr (.inr hC)))
    have hl := left _ (root_is_clade a)
    have hr := right _ (root_is_clade b)
    have ht := pos _ ((clade_join a b _).mpr (.inl rfl))
    rw [split_product_join, split_product_join, posteriorSplit, ha h.1 left, hb h.2.1 right,
      clade_product_join u a b h.2.2, join_support]
    field_simp

private lemma call_positive (b : Bool) (r : ℝ) (hr : 0 < r ∧ r < 1) :
    0 < callMass b r := by
  cases b
  · exact sub_pos.mpr hr.2
  · exact hr.1

theorem call_weight_positive {α ι : Type} [DecidableEq α] (panel : Finset ι)
    (test : ι → Finset α) (observed : ι → Bool) (s f : ι → ℝ)
    (sensitivity : ∀ i ∈ panel, 0 < s i ∧ s i < 1)
    (falsePositive : ∀ i ∈ panel, 0 < f i ∧ f i < 1)
    (C : Finset α) :
    0 < callWeight panel test observed s f C := by
  unfold callWeight
  apply prod_pos
  intro i hi
  split
  · exact div_pos (call_positive _ _ (sensitivity i hi)) (call_positive _ _ (falsePositive i hi))
  · exact one_pos

theorem call_likelihood_ratio {α ι : Type} [DecidableEq α] (panel : Finset ι)
    (test : ι → Finset α) (observed : ι → Bool) (s f : ι → ℝ)
    (sensitivity : ∀ i ∈ panel, 0 < s i ∧ s i < 1)
    (falsePositive : ∀ i ∈ panel, 0 < f i ∧ f i < 1)
    (G : Tree α) :
    0 < absentLikelihood panel observed f ∧ 0 < callLikelihood panel test observed s f G ∧
    callLikelihood panel test observed s f G / absentLikelihood panel observed f =
      ∏ C ∈ (clades G).toFinset, callWeight panel test observed s f C := by
  unfold absentLikelihood callLikelihood callWeight
  refine ⟨prod_pos (fun i hi => call_positive _ _ (falsePositive i hi)), ?_, ?_⟩
  · refine prod_pos fun i hi => call_positive _ _ ?_
    split
    · exact sensitivity i hi
    · exact falsePositive i hi
  rw [prod_comm, ← prod_div_distrib]
  apply prod_congr rfl
  intro i hi
  rw [prod_ite_eq]
  by_cases hit : test i ∈ clades G
  · simp [hit]
  · simp [hit, div_self (call_positive (observed i) (f i) (falsePositive i hi)).ne']

theorem noisy_tree_posterior {α ι : Type} [DecidableEq α] (panel : Finset ι)
    (test : ι → Finset α) (observed : ι → Bool) (s f : ι → ℝ)
    (sensitivity : ∀ i ∈ panel, 0 < s i ∧ s i < 1)
    (falsePositive : ∀ i ∈ panel, 0 < f i ∧ f i < 1)
    (p : Finset α → Finset α → ℝ) (I : Finset α → ℝ) (G : Tree α) (nd : (leaves G).Nodup)
    (leafValue : ∀ x, I {x} = callWeight panel test observed s f {x})
    (pos : ∀ C ∈ clades G, 0 < I C) :
    splitProduct (posteriorSplit p (callWeight panel test observed s f) I) G =
      splitProduct p G * callLikelihood panel test observed s f G /
        (absentLikelihood panel observed f * I (support G)) := by
  rw [posterior_telescope p _ I G nd leafValue pos,
    ← (call_likelihood_ratio panel test observed s f sensitivity falsePositive G).2.2,
    ← mul_div_assoc, div_div]

end ReconciliationUncertainty
