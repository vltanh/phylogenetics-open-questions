module
public import AlloppPrior.AgeDefs
public import AlloppPrior.Main

@[expose] public noncomputable section
namespace AlloppPrior
open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem complete_counts {d t : ℕ} {es : List Event} (h : Complete d t es) :
    diploidCount es + 1 = d + 2 * hybridCount es ∧
    tetraploidCount es + hybridCount es = t ∧
    es.length = diploidCount es + tetraploidCount es + hybridCount es := by
  induction h with
  | stop => simp [diploidCount, tetraploidCount, hybridCount]
  | @step d t e es he h ih =>
      cases e with
      | diploid i =>
          have hi : 2 ≤ d := legal_diploid he
          simp only [nextD, nextT] at ih
          simp only [diploidCount, tetraploidCount, hybridCount, List.filter_cons,
            List.length_cons, Bool.false_eq_true, ite_false, ite_true] at *
          omega
      | tetraploid i =>
          have hi : 2 ≤ t := legal_diploid he
          simp only [nextD, nextT] at ih
          simp only [diploidCount, tetraploidCount, hybridCount, List.filter_cons,
            List.length_cons, Bool.false_eq_true, ite_false, ite_true] at *
          omega
      | hybrid i =>
          have hi : 0 < t := by simpa [legal] using (lt_of_le_of_lt (Nat.zero_le i) he)
          simp only [nextD, nextT] at ih
          simp only [diploidCount, tetraploidCount, hybridCount, List.filter_cons,
            List.length_cons, Bool.false_eq_true, ite_false, ite_true] at *
          omega

theorem complete_dimension {d t : ℕ} {es : List Event} (h : Complete d t es) :
    es.length + 1 = d + t + 2 * hybridCount es ∧ es.length + 1 ≤ d + 3 * t := by
  obtain ⟨hD, hT, hL⟩ := complete_counts h
  omega

theorem enumerated_complete (fuel d t : ℕ) (es : List Event)
    (he : es ∈ histories fuel d t) : Complete d t es := by
  induction fuel generalizing d t es with
  | zero =>
      by_cases hs : d = 1 ∧ t = 0
      · rcases hs with ⟨rfl, rfl⟩
        have hes : es = [] := by simpa [histories] using he
        subst es
        exact .stop
      · simp [histories, hs] at he
  | succ fuel ih =>
      by_cases hs : d = 1 ∧ t = 0
      · rcases hs with ⟨rfl, rfl⟩
        have hes : es = [] := by simpa [histories] using he
        subst es
        exact .stop
      · simp only [histories, ite_eq_right hs, List.mem_append, List.mem_flatMap,
          List.mem_map, List.mem_range] at he
        rcases he with (⟨i, hi, tail, htail, rfl⟩ | ⟨i, hi, tail, htail, rfl⟩) |
          ⟨i, hi, tail, htail, rfl⟩
        · exact .step hi (ih (d - 1) t tail htail)
        · exact .step hi (ih d (t - 1) tail htail)
        · exact .step hi (ih (d + 2) (t - 1) tail htail)

/-- Every legal complete history appears once its finite length fits in the budget. -/
theorem complete_enumerated {d t : ℕ} {es : List Event} (he : Complete d t es)
    (fuel : ℕ) (hlen : es.length ≤ fuel) : es ∈ histories fuel d t := by
  induction he generalizing fuel with
  | stop => cases fuel <;> simp [histories]
  | @step d t e es hlegal htail ih =>
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          have hs := legal_nonterminal hlegal
          have hp := ih fuel (by simpa using Nat.le_of_succ_le_succ hlen)
          cases e with
          | diploid i =>
              simp only [histories, ite_eq_right hs, List.mem_append, List.mem_flatMap,
                List.mem_map, List.mem_range]
              exact Or.inl (Or.inl ⟨i, hlegal, es, hp, rfl⟩)
          | tetraploid i =>
              simp only [histories, ite_eq_right hs, List.mem_append, List.mem_flatMap,
                List.mem_map, List.mem_range]
              exact Or.inl (Or.inr ⟨i, hlegal, es, hp, rfl⟩)
          | hybrid i =>
              simp only [histories, ite_eq_right hs, List.mem_append, List.mem_flatMap,
                List.mem_map, List.mem_range]
              exact Or.inr ⟨i, hlegal, es, hp, rfl⟩

theorem complete_support (fuel d t : ℕ) (hf : d + 3 * t ≤ fuel + 1) (es : List Event) :
    es ∈ histories fuel d t ↔ Complete d t es := by
  exact ⟨enumerated_complete fuel d t es, fun h => complete_enumerated h fuel
    (by have := complete_dimension h; omega)⟩

theorem complete_exists (fuel d t : ℕ) (hd : 0 < d + t) (hf : d + 3*t ≤ fuel+1) :
    ∃ es, Complete d t es := by
  induction fuel generalizing d t with
  | zero =>
    obtain rfl : d = 1 := by omega
    obtain rfl : t = 0 := by omega
    exact ⟨[], .stop⟩
  | succ fuel ih =>
    by_cases ht : 0 < t
    · obtain ⟨es,he⟩ := ih (d+2) (t-1) (by omega) (by omega)
      exact ⟨.hybrid 0 :: es, .step ht he⟩
    have h0 : t = 0 := by omega
    subst t
    by_cases hd1 : d = 1
    · subst d
      exact ⟨[], .stop⟩
    obtain ⟨es,he⟩ := ih (d-1) 0 (by omega) (by omega)
    exact ⟨.diploid 0 :: es, .step (Nat.choose_pos (by omega : 2 ≤ d)) he⟩

theorem ageDP_sum (g : ℕ → ℝ) (fuel d t h : ℕ) :
    ((histories fuel d t).map fun es => g (h + hybridCount es)).sum = ageDP g fuel d t h := by
  induction fuel generalizing d t h with
  | zero =>
    by_cases hs : d = 1 ∧ t = 0 <;> simp [ageDP, histories, hs, hybridCount]
  | succ fuel ih =>
    by_cases hs : d = 1 ∧ t = 0
    · simp [ageDP, histories, hs, hybridCount]
    · simp only [histories, ageDP, ite_eq_right hs, List.map_append, List.sum_append]
      rw [branch_sum, branch_sum, branch_sum]
      have hd (i : ℕ) (es : List Event) :
          hybridCount (.diploid i :: es) = hybridCount es := by simp [hybridCount]
      have ht (i : ℕ) (es : List Event) :
          hybridCount (.tetraploid i :: es) = hybridCount es := by simp [hybridCount]
      have hh (i : ℕ) (es : List Event) :
          h + hybridCount (.hybrid i :: es) = (h + 1) + hybridCount es := by
        simp [hybridCount]
        omega
      simp only [hd, ht, hh, ih, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem ageDP_normalizer (v : ℕ → ℝ) (fuel d t : ℕ) :
    ageNormalizer (fun es => v (hybridCount es)) (histories fuel d t) =
      ageDP (dimensionWeight d t v) fuel d t 0 := by
  rw [← ageDP_sum, ageNormalizer]
  congr 1
  apply List.map_congr_left
  intro es he
  have dim := complete_dimension (enumerated_complete fuel d t es he)
  have hn : d + t + 2 * hybridCount es - 1 = es.length := by omega
  simp [ageWeight, dimensionWeight, hn]

theorem age_positive (w : List Event → ℝ) (fuel d t : ℕ)
    (hd : 0 < d + t) (hf : d + 3*t ≤ fuel+1)
    (hw : ∀ es, Complete d t es → 0 < w es) :
    0 < ageNormalizer w (histories fuel d t) := by
  obtain ⟨es,he⟩ := complete_exists fuel d t hd hf
  have hit := (complete_support fuel d t hf es).2 he
  have hp : ∀ x ∈ histories fuel d t, 0 < ageWeight w x := by
    intro x hx
    exact div_pos (hw x (enumerated_complete _ _ _ _ hx)) (by positivity)
  unfold ageNormalizer
  generalize histories fuel d t = xs at hit hp ⊢
  induction xs with
  | nil => simp at hit
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons]
    apply add_pos_of_pos_of_nonneg (hp x (by simp))
    apply List.sum_nonneg
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact (hp z (by simp [hz])).le

theorem complete_count_exists (d t h : ℕ) (hd : 0 < d + t)
    (ht : (t = 0 ∧ h = 0) ∨ (1 ≤ h ∧ h ≤ t)) :
    ∃ es, Complete d t es ∧ hybridCount es = h := by
  induction t generalizing d h with
  | zero =>
    obtain rfl : h = 0 := by omega
    obtain ⟨es,he⟩ := complete_exists d d 0 hd (by omega)
    have := complete_counts he
    exact ⟨es,he,by omega⟩
  | succ t ih =>
    by_cases hh : h = t+1
    · subst h
      obtain ⟨es,he,hc⟩ := ih (d+2) t (by omega) (by omega)
      refine ⟨.hybrid 0 :: es, .step (Nat.succ_pos _) he, ?_⟩
      simp [hybridCount] at hc ⊢
      exact hc
    · obtain ⟨es,he,hc⟩ := ih d h (by omega) (by omega)
      refine ⟨.tetraploid 0 :: es, .step (Nat.choose_pos (by omega : 2 ≤ t+1)) he, ?_⟩
      simpa [hybridCount] using hc

theorem complete_count_iff (d t h : ℕ) (hd : 0 < d + t) :
    (∃ es, Complete d t es ∧ hybridCount es = h) ↔
      (t = 0 ∧ h = 0) ∨ (1 ≤ h ∧ h ≤ t) := by
  refine ⟨?_, complete_count_exists d t h hd⟩
  rintro ⟨es,he,rfl⟩
  clear hd
  induction he with
  | stop => simp [hybridCount]
  | @step d t e es hleg tail ih =>
    cases e with
    | diploid i =>
      simpa [hybridCount, nextT] using ih
    | tetraploid i =>
      have ht : 2 ≤ t := legal_diploid hleg
      simp [hybridCount, nextT] at ih ⊢
      omega
    | hybrid i =>
      have ht := (complete_counts tail).2.1
      simp only [nextT] at ht
      have hi : i < t := hleg
      have hh : hybridCount (.hybrid i :: es) = hybridCount es + 1 := by simp [hybridCount]
      rw [hh]
      exact Or.inr (by omega)

end AlloppPrior
