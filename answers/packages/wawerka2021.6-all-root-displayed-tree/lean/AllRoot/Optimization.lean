import AllRoot.Defs

namespace AllRoot

theorem complete_regular {r : ℕ} (d : Demand r) (h : Regular d) :
    Completion d (complete d) := by
  intro j b hb
  cases b with
  | false =>
      have ht : true ∉ d j := fun hx => h j ⟨hb,hx⟩
      simp [complete, ht]
  | true => simp [complete, hb]

theorem regular_of_completion {r : ℕ} (d : Demand r) (s : Fin r → Bool)
    (h : Completion d s) : Regular d := by
  intro j hj
  have hf := h j false hj.1
  have ht := h j true hj.2
  have : (false : Bool) = true := hf.symm.trans ht
  cases this

theorem regular_iff_completion {r : ℕ} (d : Demand r) :
    Regular d ↔ ∃ s, Completion d s := by
  constructor
  · intro h
    exact ⟨complete d, complete_regular d h⟩
  · rintro ⟨s,hs⟩
    exact regular_of_completion d s hs

theorem union_completion {I : Type*} [Fintype I] [DecidableEq I] {r : ℕ}
    (active : Finset I) (d : I → Demand r) (s : Fin r → Bool)
    (h : Completion (unionDemand active d) s) (i : I) (hi : i ∈ active) :
    Completion (d i) s := by
  intro j b hb
  apply h j b
  exact Finset.mem_biUnion.mpr ⟨i,hi,hb⟩

theorem shared_completion {I : Type*} [Fintype I] [DecidableEq I] {r : ℕ}
    (active : Finset I) (d : I → Demand r)
    (h : Regular (unionDemand active d)) :
    ∃ s, ∀ i ∈ active, Completion (d i) s := by
  refine ⟨complete (unionDemand active d), ?_⟩
  intro i hi
  exact union_completion active d _ (complete_regular _ h) i hi

theorem shared_completion_iff {I : Type*} [Fintype I] [DecidableEq I] {r : ℕ}
    (active : Finset I) (d : I → Demand r) :
    Regular (unionDemand active d) ↔ ∃ s, ∀ i ∈ active, Completion (d i) s := by
  constructor
  · exact shared_completion active d
  · rintro ⟨s,hs⟩
    apply regular_of_completion (unionDemand active d) s
    intro j b hb
    obtain ⟨i,hi,hb⟩ := Finset.mem_biUnion.mp hb
    exact hs i hi j b hb

theorem weighted_lower {I : Type*} [Fintype I] (w d c : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, d i ≤ c i) :
    (∑ i, w i*d i) ≤ ∑ i, w i*c i := by
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hd i) (hw i))

theorem zero_weight_attainment {I : Type*} [Fintype I] (w d c : I → ℝ)
    (hc : ∀ i, w i ≠ 0 → c i = d i) :
    (∑ i, w i*c i) = ∑ i, w i*d i := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : w i = 0
  · simp [h]
  · rw [hc i h]

/- Source semantic input is deliberately visible: d is a lower bound for
each gene and every admissible common switching/root tuple, and the chosen
tuple attains d on every positive-weight gene. These are supplied on paper
by the published rooted scenario/certificate results, after Messages.lean
proves that the new computation is their all-edge shared evaluation. -/
theorem joint_optimality {I S : Type*} [Fintype I]
    (admissible : S → Prop) (cost : I → S → ℝ)
    (w d : I → ℝ) (x : S) (hx : admissible x)
    (hw : ∀ i, 0 ≤ w i)
    (lower : ∀ y, admissible y → ∀ i, d i ≤ cost i y)
    (attains : ∀ i, w i ≠ 0 → cost i x = d i) :
    IsMinimum admissible (fun y => ∑ i, w i * cost i y) x := by
  refine ⟨hx, ?_⟩
  intro y hy
  change (∑ i, w i * cost i x) ≤ ∑ i, w i * cost i y
  rw [zero_weight_attainment w d (fun i => cost i x) attains]
  exact weighted_lower w d (fun i => cost i y) hw (lower y hy)

/- Common regularity discharges attainment using the rooted certificate
property for each gene. The chosen root tuple is part of candidate. -/
theorem regular_joint_optimality {I S : Type*} [Fintype I] [DecidableEq I]
    {r : ℕ} (admissible : S → Prop) (cost : I → S → ℝ)
    (w d : I → ℝ) (active : Finset I) (demands : I → Demand r)
    (candidate : (Fin r → Bool) → S)
    (hactive : ∀ i, i ∈ active ↔ w i ≠ 0)
    (hw : ∀ i, 0 ≤ w i)
    (hreg : Regular (unionDemand active demands))
    (feasible : ∀ s, admissible (candidate s))
    (lower : ∀ y, admissible y → ∀ i, d i ≤ cost i y)
    (realizes : ∀ i s, w i ≠ 0 → Completion (demands i) s →
      cost i (candidate s) = d i) :
    IsMinimum admissible (fun y => ∑ i, w i * cost i y)
      (candidate (complete (unionDemand active demands))) := by
  apply joint_optimality admissible cost w d _ (feasible _) hw lower
  intro i hi
  apply realizes i _ hi
  exact union_completion active demands _ (complete_regular _ hreg) i
    ((hactive i).mpr hi)

/- Overlap of the two branches is permitted. Distinct switching choices
can yield the same displayed tree, so disjointness would be false. -/
theorem branch_minimum {S : Type*} (p p₀ p₁ : S → Prop) (c : S → ℝ)
    (cover : ∀ y, p y ↔ p₀ y ∨ p₁ y) (x₀ x₁ : S)
    (h₀ : IsMinimum p₀ c x₀) (h₁ : IsMinimum p₁ c x₁) :
    IsMinimum p c (if c x₀ ≤ c x₁ then x₀ else x₁) := by
  classical
  by_cases h : c x₀ ≤ c x₁
  · simp only [if_pos h]
    refine ⟨(cover x₀).mpr (Or.inl h₀.1), ?_⟩
    intro y hy
    rcases (cover y).mp hy with hy | hy
    · exact h₀.2 y hy
    · exact h.trans (h₁.2 y hy)
  · simp only [if_neg h]
    have hle : c x₁ ≤ c x₀ := le_of_lt (lt_of_not_ge h)
    refine ⟨(cover x₁).mpr (Or.inr h₁.1), ?_⟩
    intro y hy
    rcases (cover y).mp hy with hy | hy
    · exact hle.trans (h₀.2 y hy)
    · exact h₁.2 y hy

theorem bool_branch_cover {r : ℕ} (allowed : (Fin r → Bool) → Prop)
    (j : Fin r) (s : Fin r → Bool) :
    allowed s ↔ (allowed s ∧ s j = false) ∨ (allowed s ∧ s j = true) := by
  constructor
  · intro h
    cases s j
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨h, rfl⟩
  · rintro (h | h) <;> exact h.1

theorem negative_weight_invalid :
    (0 : ℝ) ≤ 1 ∧ ¬((-1 : ℝ)*0 ≤ (-1)*1) := by norm_num

theorem maxCalls_closed (k : ℕ) : maxCalls k + 1 = 2^(k+1) := by
  induction k with
  | zero => norm_num [maxCalls]
  | succ k ih =>
      simp only [maxCalls]
      rw [pow_succ]
      omega

theorem maxCalls_exact (k : ℕ) : maxCalls k = 2^(k+1)-1 := by
  have h := maxCalls_closed k
  omega

theorem search_call_bound (t : SearchShape) (k : ℕ) (h : searchDepth t ≤ k) :
    searchCalls t ≤ maxCalls k := by
  induction k generalizing t with
  | zero =>
      cases t with
      | leaf => simp [searchCalls, maxCalls]
      | branch a b => simp [searchDepth] at h
  | succ k ih =>
      cases t with
      | leaf => simp [searchCalls, maxCalls]
      | branch a b =>
          have ha : searchDepth a ≤ k := by simp only [searchDepth] at h; omega
          have hb : searchDepth b ≤ k := by simp only [searchDepth] at h; omega
          have hca := ih a ha
          have hcb := ih b hb
          simp only [searchCalls, maxCalls]
          omega

end AllRoot
