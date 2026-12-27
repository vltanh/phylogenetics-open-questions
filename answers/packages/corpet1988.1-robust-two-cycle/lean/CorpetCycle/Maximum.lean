module

public import CorpetCycle.Bounds

@[expose] public section

namespace CorpetCycle

section Maximum

variable {α : Type*} (score : α → ℝ)

lemma chooseMax_none (xs : List α) : chooseMax score xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [chooseMax]
  | cons a xs =>
      cases h : chooseMax score xs <;> simp [chooseMax, h]
      split <;> simp

lemma chooseMax_mem {xs : List α} {a : α} (h : chooseMax score xs = some a) : a ∈ xs := by
  induction xs generalizing a with
  | nil => simp [chooseMax] at h
  | cons b xs ih =>
      cases ht : chooseMax score xs with
      | none =>
          simp only [chooseMax, ht] at h
          cases Option.some.inj h
          exact List.mem_cons_self
      | some c =>
          simp only [chooseMax, ht] at h
          split_ifs at h with hbc
          · cases Option.some.inj h
            exact List.mem_cons_of_mem _ (ih ht)
          · cases Option.some.inj h
            exact List.mem_cons_self

lemma chooseMax_upper {xs : List α} {a : α} (h : chooseMax score xs = some a) :
    ∀ b ∈ xs, score b ≤ score a := by
  induction xs generalizing a with
  | nil => simp [chooseMax] at h
  | cons c xs ih =>
      cases ht : chooseMax score xs with
      | none =>
          have hx : xs = [] := (chooseMax_none score xs).mp ht
          subst xs
          simp only [chooseMax] at h
          cases Option.some.inj h
          intro b hb
          have hb' : b = c := by simpa using hb
          subst b
          exact le_rfl
      | some d =>
          have htail := ih ht
          simp only [chooseMax, ht] at h
          split_ifs at h with hcd
          · cases Option.some.inj h
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · exact hcd.le
            · exact htail b hb
          · cases Option.some.inj h
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · exact le_rfl
            · exact (htail b hb).trans (le_of_not_gt hcd)

lemma chooseMax_eq_of_strict {xs : List α} {a : α} (ha : a ∈ xs)
    (hbest : ∀ b ∈ xs, b ≠ a → score b < score a) : chooseMax score xs = some a := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
      by_cases hba : b = a
      · subst b
        cases ht : chooseMax score xs with
        | none => simp [chooseMax, ht]
        | some c =>
            have hc := chooseMax_mem score ht
            have hnot : ¬score a < score c := by
              by_cases hca : c = a
              · simp [hca]
              · exact not_lt_of_ge (hbest c (List.mem_cons_of_mem _ hc) hca).le
            simp [chooseMax, ht, hnot]
      · have hat : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hba)
        have ht : chooseMax score xs = some a :=
          ih hat (fun c hc hca => hbest c (List.mem_cons_of_mem _ hc) hca)
        have hlt := hbest b List.mem_cons_self hba
        simp [chooseMax, ht, hlt]

end Maximum

/-- All legal competing traces are compared, not just local perturbations. -/
theorem optimalTrace_of_certificate {θ : Parameters} (hθ : InBox θ)
    {P Q : Profile} {t : Trace} (h : CertifiedMerge P Q t) : optimalTrace θ P Q = t := by
  unfold optimalTrace
  rw [chooseMax_eq_of_strict _ h.1]
  · rfl
  · intro u hu hut
    exact dominance_sound hθ (h.2 u hu hut)

lemma initial_optimum_of_certificate {θ : Parameters} (hθ : InBox θ)
    {i j : ℕ} (h : CertifiedInitial i j) :
    pairOptimum θ i j = eval (initialFeature i j) θ := by
  obtain ⟨t, ht, hfeature⟩ := h.1
  let P := sequenceProfile i
  let Q := sequenceProfile j
  let score := fun u => eval (traceFeature P Q u) θ
  cases hx : chooseMax score (traces P.length Q.length) with
  | none =>
      have hempty := (chooseMax_none score _).mp hx
      change t ∈ traces P.length Q.length at ht
      rw [hempty] at ht
      simp at ht
  | some u =>
      have hu := chooseMax_mem score hx
      have hle := chooseMax_upper score hx t ht
      have huf : traceFeature P Q u = initialFeature i j := by
        rcases h.2 u hu with heq | hdom
        · exact heq
        · have hlt := dominance_sound hθ hdom
          have htval : score t = eval (initialFeature i j) θ := by
            simp only [score, P, Q, hfeature]
          change score u < eval (initialFeature i j) θ at hlt
          rw [htval] at hle
          exact False.elim (not_lt_of_ge hle hlt)
      change score ((chooseMax score (traces P.length Q.length)).getD []) =
        eval (initialFeature i j) θ
      rw [hx]
      simpa only [Option.getD_some, score] using congrArg (fun f => eval f θ) huf

end CorpetCycle
