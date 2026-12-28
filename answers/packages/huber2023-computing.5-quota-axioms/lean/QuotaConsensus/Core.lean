module

public import QuotaConsensus.Defs

@[expose] public section

namespace QuotaConsensus
open Finset
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
variable {P : ι → System α} {w : ι → ℚ}

theorem mem_consensus (p q : ℚ) (a : SP α) :
    a ∈ consensus P w p q ↔ quota p q a < support P w a := by
  classical
  simp [consensus]

omit [Fintype α] in
theorem support_unanimous (hw : Weights w) (a : SP α)
    (ha : ∀ i, a ∈ P i) : support P w a = 1 := by
  simp [support, ha, hw.2]

omit [Fintype α] in
theorem positive_has_voter (a : SP α) (ha : 0 < support P w a) :
    ∃ i, a ∈ P i := by
  classical
  by_contra h
  have hn : ∀ i, a ∉ P i := by simpa using h
  simp [support, hn] at ha

omit [Fintype α] in
theorem support_mono (hw : Weights w) (a b : SP α)
    (hab : ∀ i, a ∈ P i → b ∈ P i) : support P w a ≤ support P w b := by
  classical
  apply Finset.sum_le_sum
  intro i hi
  by_cases ha : a ∈ P i
  · simp [ha, hab i ha]
  · by_cases hb : b ∈ P i
    · simpa [ha, hb] using hw.1 i
    · simp [ha, hb]

omit [Fintype α] in
theorem common_two (hw : Weights w) (a b : SP α)
    (h : 1 < support P w a + support P w b) :
    ∃ i, a ∈ P i ∧ b ∈ P i := by
  classical
  by_contra hn
  have no : ∀ i, ¬(a ∈ P i ∧ b ∈ P i) := by simpa using hn
  have hb : support P w a + support P w b ≤ ∑ i, w i := by
    rw [support, support, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hnw := hw.1 i
    have hno := no i
    by_cases ha : a ∈ P i <;> by_cases hb : b ∈ P i <;>
      simp_all
  rw [hw.2] at hb
  linarith

omit [Fintype α] in
theorem common_three (hw : Weights w) (a b c : SP α)
    (h : 2 < support P w a + support P w b + support P w c) :
    ∃ i, a ∈ P i ∧ b ∈ P i ∧ c ∈ P i := by
  classical
  by_contra hn
  have no : ∀ i, ¬(a ∈ P i ∧ b ∈ P i ∧ c ∈ P i) := by simpa using hn
  have hb : support P w a + support P w b + support P w c ≤ ∑ i, 2 * w i := by
    rw [support, support, support, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hnw := hw.1 i
    have hno := no i
    by_cases ha : a ∈ P i <;> by_cases hb : b ∈ P i <;>
      by_cases hc : c ∈ P i <;> simp_all <;> linarith
  have hs : (∑ i, 2 * w i) = 2 := by rw [← Finset.mul_sum, hw.2]; norm_num
  rw [hs] at hb
  linarith

theorem compatible_of_margins (hw : Weights w) (hP : ∀ i, Compatible (P i))
    (F : System α) (hr : (Finset.univ, ∅) ∈ F)
    (ht : ∀ x : α, ({x}, ∅) ∈ F)
    (hs : ∀ a ∈ F, a.2 ≠ ∅ → stem a ∈ F)
    (hhalf : ∀ a ∈ F, (1 : ℚ) / 2 < support P w a)
    (hthird : ∀ a ∈ F, a.2 ≠ ∅ → (2 : ℚ) / 3 < support P w a) :
    Compatible F := by
  refine ⟨?_, hr, ht, hs, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi⟩ := positive_has_voter a (by linarith [hhalf a ha])
    exact (hP i).valid a hi
  · intro a ha b hb hab
    obtain ⟨i, hi, hj⟩ := common_two hw a b (by linarith [hhalf a ha, hhalf b hb])
    exact (hP i).pairs a hi b hj hab
  · intro a ha b hb c hc hf
    have hA : a.2 ≠ ∅ := hf.2.2.1
    have hB : b.2 ≠ ∅ := by rw [← hf.1]; exact hA
    have hC : c.2 ≠ ∅ := by rw [← hf.2.1]; exact hB
    obtain ⟨i, hi, hj, hk⟩ := common_three hw a b c (by
      linarith [hthird a ha hA, hthird b hb hB, hthird c hc hC])
    exact (hP i).triples a hi b hj c hk hf

omit [Fintype α] in
theorem quota_half {p q : ℚ} (hp : (1 : ℚ) / 2 ≤ p)
    (hq : (2 : ℚ) / 3 ≤ q) (a : SP α) : (1 : ℚ) / 2 ≤ quota p q a := by
  unfold quota
  split_ifs <;> linarith

theorem consensus_compatible (hw : Weights w) (hP : ∀ i, Compatible (P i))
    {p q : ℚ} (hp : (1 : ℚ) / 2 ≤ p) (hq : (2 : ℚ) / 3 ≤ q)
    (hpq : p ≤ q) (hp1 : p < 1) (hq1 : q < 1) :
    Compatible (consensus P w p q) := by
  apply compatible_of_margins hw hP
  · rw [mem_consensus, support_unanimous hw _ (fun i => (hP i).root)]
    simpa [quota] using hpq.trans_lt hq1
  · intro x
    rw [mem_consensus, support_unanimous hw _ (fun i => (hP i).tips x)]
    simpa [quota] using hp1
  · intro a ha hne
    have ha' := (mem_consensus p q a).mp ha
    have hm := support_mono hw a (stem a) (fun i hi => (hP i).stems a hi hne)
    apply (mem_consensus p q (stem a)).mpr
    have haQuota : quota p q a = q := by simp [quota, hne]
    have hsQuota : quota p q (stem a) = p := by simp [quota, stem]
    rw [haQuota] at ha'
    rw [hsQuota]
    exact lt_of_le_of_lt hpq (ha'.trans_le hm)
  · intro a ha
    have ha' := (mem_consensus p q a).mp ha
    linarith [quota_half hp hq a]
  · intro a ha hne
    have ha' := (mem_consensus p q a).mp ha
    simp only [quota, hne, ite_false] at ha'
    linarith

end QuotaConsensus
