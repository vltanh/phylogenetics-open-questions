module

public import TaxonSplits.Mass

@[expose] public noncomputable section

open Finset TaxonSplits
open scoped Classical

namespace TaxonSplitsProof

variable {n : ℕ} {i j k l : Fin n} {s t : Split n}

variable {w : Split n → ℝ} {u : Fin n → ℝ} {F : Distance n} {a b c d : Fin n}

lemma cross_ne (ha : a ∈ s.val) (hc : c ∈ opposite s) : a ≠ c :=
  fun h => mem_opp.mp hc (h ▸ ha)

lemma difference (hf : Represents F w u) (ha : a ∈ s.val) (hb : b ∈ s.val)
    (hc : c ∈ opposite s) (hd : d ∈ opposite s) :
    F a c + F b d - (u a + u b + paths w a b) - (u c + u d + paths w c d) =
      2 * (mass w a b c d - mass w a c b d) := by
  rw [hf.2 a c (cross_ne ha hc),hf.2 b d (cross_ne hb hd),← path_difference]
  ring

lemma pair_upper (hf : Represents F w u) (hu : ∀ i, 0 ≤ u i) (a b : Fin n) :
    F a b ≤ u a + u b + paths w a b := by
  by_cases h : a = b
  · subst b
    rw [hf.1]
    simpa [paths,crossing,splitType] using add_nonneg (hu a) (hu a)
  exact (hf.2 a b h).le

lemma paths_flip (w : Split n → ℝ) (a b : Fin n) : paths w b a = paths w a b := by
  exact sum_congr rfl fun t _ => by simp [crossing,splitType,iff_comm]

lemma mass_flip (w : Split n → ℝ) (a b c d : Fin n) : mass w a b d c = mass w a b c d := by
  exact sum_congr rfl fun t _ => by simp [dividesPair,and_comm,and_left_comm,and_assoc]

lemma index_lower (hf : Represents F w u) (hw : ∀ t, 0 ≤ w t) (hu : ∀ i, 0 ≤ u i)
    (h : Circular w) (ha : a ∈ s.val) (hb : b ∈ s.val)
    (hc : c ∈ opposite s) (hd : d ∈ opposite s) : w s ≤ fourPoint F a b c d := by
  have hh : dividesPair s a b c d := .inl ⟨ha,hb,mem_opp.mp hc,mem_opp.mp hd⟩
  unfold fourPoint
  by_cases hws : w s = 0
  · rw [hws]
    exact div_nonneg (le_max_left _ _) (by norm_num)
  have hab := pair_upper hf hu a b
  have hcd := pair_upper hf hu c d
  have hl := at_least hw hh
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply le_max_of_le_right
  rcases cross_zero h hh hws with he|he
  · have hq := difference hf ha hb hc hd
    linarith [le_max_left (F a c + F b d) (F a d + F b c)]
  have hq := difference hf ha hb hd hc
  rw [mass_flip,paths_flip w c d] at hq
  linarith [le_max_right (F a c + F b d) (F a d + F b c)]

/-- `thm:circular` A circular split sum has the prescribed isolation indices. -/
theorem circular_index {n : ℕ} (F : Distance n) (w : Split n → ℝ) (u : Fin n → ℝ)
    (hf : Represents F w u) (hw : ∀ t, 0 ≤ w t) (hu : ∀ i, 0 ≤ u i) (h : Circular w)
    (s : Split n) : IsIndex F s (w s) := by
  refine ⟨fun _ ha _ hb _ hc _ hd => index_lower hf hw hu h ha hb hc hd,?_⟩
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,he⟩ := exact_witness h s
  refine ⟨a,ha,b,hb,c,hc,d,hd,le_antisymm ?_ (index_lower hf hw hu h ha hb hc hd)⟩
  have h₁ := difference hf ha hb hc hd
  have h₂ := difference hf ha hb hd hc
  rw [mass_flip,paths_flip w c d] at h₂
  rw [fourPoint,hf.2 a b hab,hf.2 c d hcd]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  refine max_le (by linarith [hw s]) ?_
  rcases max_choice (F a c + F b d) (F a d + F b c) with e|e <;>
    rw [e] <;> linarith [mass_nn hw a c b d,mass_nn hw a d b c]

end TaxonSplitsProof
