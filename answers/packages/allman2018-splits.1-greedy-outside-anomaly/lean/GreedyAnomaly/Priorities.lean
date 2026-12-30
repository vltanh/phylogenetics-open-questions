module

public import GreedyAnomaly.Defs

@[expose] public section
namespace GreedyAnomaly

private theorem order_from_margins {w : Witness} (hw : Margins w)
    {k : Nat} (p : Event k → ℝ)
    (hs : ∀ a b : Event k, ideal w a + w.gap ≤ ideal w b → p a < p b) :
    Priorities w p := by
  obtain ⟨_, _, _, _, _, mt, ab, bc, low, lo, hi, first⟩ := hw
  have cast (a b : ℚ) (h : a + w.gap ≤ b) : (a : ℝ) + w.gap ≤ (b : ℝ) := by
    exact_mod_cast h
  refine ⟨fun t ht h => hs _ _ (cast _ _ (mt t ht h)), ?_, ?_, hs _ _ (cast _ _ ab),
    hs _ _ (cast _ _ bc), fun s hs' ha hb hc => hs _ _ (cast _ _ (low s hs' ha hb hc)), ?_⟩
  · intro t
    apply hs
    simp only [ideal, zero_add]
    exact_mod_cast lo
  · intro i
    apply hs
    simp only [ideal]
    exact_mod_cast first
  · intro s
    apply hs
    simp only [ideal, zero_add]
    exact_mod_cast hi

theorem coordinate_stability {w : Witness} (hw : Margins w)
    {k : Nat} (p : Event k → ℝ) (η : ℝ)
    (hη : 2 * η < (w.gap : ℝ)) (he : ∀ i, |p i - ideal w i| ≤ η) :
    Priorities w p := by
  apply order_from_margins hw
  intro a b h
  linarith [(abs_le.mp (he a)).2, (abs_le.mp (he b)).1]

theorem mixture_stability {w : Witness} (hw : Margins w)
    {k : Nat} (p : Event k → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hg : ε < (1 - ε) * (w.gap : ℝ))
    (hm : ∀ i, (1 - ε) * ideal w i ≤ p i ∧ p i ≤ (1 - ε) * ideal w i + ε) :
    Priorities w p := by
  have hd : 0 < (w.gap : ℝ) := by
    have hq : 0 < w.gap := lt_trans (by norm_num) hw.1
    exact_mod_cast hq
  have hp : 0 ≤ 1 - ε := by
    by_contra! hn
    have := mul_neg_of_neg_of_pos hn hd
    exact (not_lt_of_ge hε) (lt_trans hg this)
  apply order_from_margins hw
  intro a b h
  linarith [mul_le_mul_of_nonneg_left h hp, (hm a).2, (hm b).1]

theorem contamination_stability {w : Witness} (hw : Margins w)
    {k : Nat} (r : Event k → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hg : ε < (w.gap : ℝ) / (1 + w.gap))
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    Priorities w (fun i => mix ε (ideal w i) (r i)) := by
  have hd : 0 < (w.gap : ℝ) := by
    have hq : 0 < w.gap := lt_trans (by norm_num) hw.1
    exact_mod_cast hq
  apply mixture_stability hw _ ε hε
  · linarith [(lt_div_iff₀ (show 0 < (1 : ℝ) + w.gap by positivity)).mp hg]
  · intro i
    unfold mix
    constructor
    · linarith [mul_nonneg hε (hr i).1]
    · linarith [mul_le_mul_of_nonneg_left (hr i).2 hε]

theorem point_contamination_tie {w : Witness} (hw : Margins w)
    (ε : ℝ) (he : ε = (w.gap : ℝ) / (1 + w.gap)) :
    mix ε (mass w.law w.target) 0 = mix ε (mass w.law w.rival) 1 := by
  have hd : 0 < (w.gap : ℝ) := by
    have hq : 0 < w.gap := lt_trans (by norm_num) hw.1
    exact_mod_cast hq
  have eq : (mass w.law w.rival : ℝ) + w.gap = (mass w.law w.target : ℝ) := by
    exact_mod_cast hw.2.1
  unfold mix
  rw [← eq, he]
  field_simp
  ring

end GreedyAnomaly
