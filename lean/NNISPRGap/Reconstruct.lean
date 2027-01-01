module

public import NNISPRGap.Census
public import NNISPRGap.Pulse
public import NNISPRGap.Distinct

@[expose] public noncomputable section

namespace NNISPRGap

open Finset

private theorem report_add (x : Row) (z w : Branch → Letter) :
    report5 x (z + w) = report5 x z + report5 x w := by
  funext i
  simp only [report5, word, Pi.add_apply, ← sum_add_distrib, ite_add_ite, add_zero]

private theorem pattern_xor (v w : Column) (t : Letter) :
    pattern v t + pattern w t = pattern (fun j => xor (v j) (w j)) t := by
  have hsum : ∀ a : Letter, a + a = 0 := by decide
  funext j
  cases hv : v j <;> cases hw : w j <;> simp [pattern, hv, hw, hsum]

private theorem flips_pair {e f : Branch} (hne : e ≠ f) {t : Letter} (ht : t ≠ 0) :
    flips (pulse e t + pulse f t) = {e, f} := by
  ext j
  rw [flips, mem_filter, Pi.add_apply, mem_insert, mem_singleton]
  by_cases hj : j = e
  · subst j
    simp [pulse, hne, ht]
  · by_cases hk : j = f <;> simp [pulse, hj, hk, ht, hne.symm]

/-- **Lemma 1** (`lem:core`). The minimum numbers of changes realizing the generating classes on a five-leaf tree. -/
theorem exact_cuts (x y : Row) (i : Split) {u : Observed} (hu : group5 i u) (s : ℝ) :
    cutRealization (report5 x) (report5 y) s (fun _ => s) u (cut5 x i) (cut5 y i) := by
  obtain ⟨t, ht, rfl⟩ := hu
  constructor
  · intro z hz
    by_cases hlow : (flips z).card < 2
    · rcases few_flips hlow with rfl | ⟨e, w, hw, rfl⟩
      · rw [report_zero] at hz
        exact (pattern_nonzero (signals_valid.1 i) ht hz.symm).elim
      · rw [report_pulse] at hz
        have hp : ∃ j, columns x j = signal i :=
          ⟨e, (pattern_eq ((columns_valid x).1 e) hw ht hz).1⟩
        rw [cut5, ite_eq_left hp, pulse_flips e hw, card_singleton]
    · rcases cut_values x i with h | h <;> omega
  · by_cases h : ∃ e, columns y e = signal i
    · have hc : cut5 y i = 1 := by rw [cut5, ite_eq_left h]
      obtain ⟨e, he⟩ := h
      refine ⟨pulse e t, ?_, ?_, fun _ _ => le_rfl⟩
      · rw [report_pulse, he]
      · rw [pulse_flips e ht, card_singleton, hc]
    · have hc : cut5 y i = 2 := by rw [cut5, ite_eq_right h]
      obtain ⟨hne, hxor⟩ := absent_pair y i hc
      refine ⟨pulse (cherryTips i).1 t + pulse (cherryTips i).2 t, ?_, ?_, fun _ _ => le_rfl⟩
      · rw [report_add, report_pulse, report_pulse, pattern_xor, ← funext hxor]
      · rw [flips_pair hne ht, card_pair hne, hc]

end NNISPRGap
