import CriticalHeight.Intervals
import CriticalHeight.Moments

noncomputable section

namespace CriticalHeight

theorem finite_tail_union {Ω J : Type*} [Fintype Ω] [Fintype J]
    (p : Law Ω) (X : J → Ω → ℝ) (m : J → ℝ) (r V : ℝ)
    (hr : 0 < r) (hV : ∀ j, moment2 p (X j) (m j) ≤ V) :
    mass p (fun ω => ∃ j, r < |X j ω - m j|)
      ≤ (Fintype.card J : ℝ) * (V / r ^ 2) := by
  simpa using finite_union_concentration p X m m 0 r V (le_refl 0) hr
    (by intro j; simp) hV

theorem root_tail {Ω V : Type*} [Fintype Ω] [Fintype V]
    (p : Law Ω) (Z : V → Ω → ℝ) (m : V → ℝ)
    (n B L D : ℝ) (hB : 0 < B) (hL : 0 < L) (hD : 0 ≤ D)
    (hcard : (Fintype.card V : ℝ) ≤ 2 * n)
    (hm : ∀ v, 8 * B * L ≤ m v)
    (hv : ∀ v, moment2 p (Z v) (m v) ≤ 18 * B * L * D) :
    mass p (fun ω => ∃ v, Z v ω < 4 * B * L) ≤ 3 * n * D / (B * L) := by
  have hsub : ∀ ω, (∃ v, Z v ω < 4 * B * L) →
      ∃ v, 4 * B * L < |Z v ω - m v| := by
    intro ω h
    obtain ⟨v, hv⟩ := h
    refine ⟨v, ?_⟩
    have hm' := hm v
    have ha := neg_abs_le (Z v ω - m v)
    nlinarith
  have ht := finite_tail_union p Z m (4 * B * L) (18 * B * L * D)
    (by positivity) hv
  have hV : 0 ≤ 18 * B * L * D / (4 * B * L) ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_right hcard hV
  calc
    _ ≤ mass p (fun ω => ∃ v, 4 * B * L < |Z v ω - m v|) := mass_mono p hsub
    _ ≤ (Fintype.card V : ℝ) * (18 * B * L * D / (4 * B * L) ^ 2) := ht
    _ ≤ 2 * n * (18 * B * L * D / (4 * B * L) ^ 2) := h1
    _ = (9 / 4 : ℝ) * n * D / (B * L) := by field_simp [ne_of_gt hB, ne_of_gt hL]; ring
    _ ≤ 3 * n * D / (B * L) := by
      have hcard0 : (0 : ℝ) ≤ Fintype.card V := by positivity
      have hn : 0 ≤ n := by linarith
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_nonneg hn hD]

theorem endpoint_tail {Ω E : Type*} [Fintype Ω] [Fintype E]
    (p : Law Ω) (X : E → Ω → ℝ) (m target : E → ℝ)
    (n B L D H : ℝ) (hB : 0 < B) (hL : 0 < L) (hD : 0 ≤ D)
    (hH : 0 < H) (hDH : 2 * D ≤ H)
    (hcard : (Fintype.card E : ℝ) ≤ 16 * n ^ 2 * B)
    (hbias : ∀ e, |m e - target e| ≤ D)
    (hv : ∀ e, moment2 p (X e) (m e) ≤ 8 * B * L * D) :
    mass p (fun ω => ∃ e, H < |X e ω - target e|)
      ≤ 512 * n ^ 2 * B ^ 2 * L * D / H ^ 2 := by
  have hsub : ∀ ω, (∃ e, H < |X e ω - target e|) →
      ∃ e, D + H / 2 < |X e ω - target e| := by
    intro ω h
    obtain ⟨e, he⟩ := h
    exact ⟨e, by linarith⟩
  have ht := finite_union_concentration p X m target D (H / 2)
    (8 * B * L * D) hD (by positivity) hbias hv
  have hV : 0 ≤ (8 * B * L * D) / (H / 2) ^ 2 := by positivity
  calc
    _ ≤ mass p (fun ω => ∃ e, D + H / 2 < |X e ω - target e|) := mass_mono p hsub
    _ ≤ (Fintype.card E : ℝ) * ((8 * B * L * D) / (H / 2) ^ 2) := ht
    _ ≤ (16 * n ^ 2 * B) * ((8 * B * L * D) / (H / 2) ^ 2) :=
      mul_le_mul_of_nonneg_right hcard hV
    _ = 512 * n ^ 2 * B ^ 2 * L * D / H ^ 2 := by field_simp [ne_of_gt hH]; ring

theorem survival_tail {Ω E : Type*} [Fintype Ω] [Fintype E]
    (p : Law Ω) (X : E → Ω → ℝ) (m : E → ℝ)
    (n B L R : ℝ) (hL : 0 ≤ L) (hR : 0 < R)
    (hcard : (Fintype.card E : ℝ) ≤ 2 * n ^ 2 * B)
    (hv : ∀ e, moment2 p (X e) (m e) ≤ L / 2) :
    mass p (fun ω => ∃ e, R < |X e ω - m e|) ≤ n ^ 2 * B * L / R ^ 2 := by
  have ht := finite_tail_union p X m R (L / 2) hR hv
  have hV : 0 ≤ (L / 2) / R ^ 2 := by positivity
  calc
    _ ≤ (Fintype.card E : ℝ) * ((L / 2) / R ^ 2) := ht
    _ ≤ (2 * n ^ 2 * B) * ((L / 2) / R ^ 2) :=
      mul_le_mul_of_nonneg_right hcard hV
    _ = n ^ 2 * B * L / R ^ 2 := by ring

/-!
The final finite experiment theorem assembles three explicit moment-based bad
events and conditional output moments. Model-independent deterministic helpers
`homology_sandwich`, `survival_deviation`, `average_moment_bound` establish the
conditional hypotheses for a concrete homology descriptor. The CTMC-to-descriptor
construction is a disclosed model bridge, not hidden in this theorem.
-/

theorem finite_reconstruction_certificate
    {Η Ξ V E W P : Type*}
    [Fintype Η] [Fintype Ξ] [Fintype V] [Fintype E] [Fintype W] [Fintype P]
    (p : Law Η) (q : Η → Law Ξ)
    (Z : V → Η → ℝ) (zm : V → ℝ)
    (F : E → Η → ℝ) (fm target : E → ℝ)
    (N : W → Η → ℝ) (nm : W → ℝ)
    (X : Η → P → Ξ → ℝ) (xm : Η → P → ℝ) (truth : P → ℝ)
    (n B L D H R C s : ℝ)
    (hn : 0 ≤ n) (hB : 0 < B) (hL : 0 < L) (hD : 0 ≤ D)
    (hH : 0 < H) (hDH : 2 * D ≤ H) (hR : 0 < R)
    (hC : 0 ≤ C) (hs : 0 < s)
    (hVcard : (Fintype.card V : ℝ) ≤ 2 * n)
    (hEcard : (Fintype.card E : ℝ) ≤ 16 * n ^ 2 * B)
    (hWcard : (Fintype.card W : ℝ) ≤ 2 * n ^ 2 * B)
    (hPcard : (Fintype.card P : ℝ) ≤ n ^ 2)
    (hzm : ∀ v, 8 * B * L ≤ zm v)
    (hzv : ∀ v, moment2 p (Z v) (zm v) ≤ 18 * B * L * D)
    (hfm : ∀ e, |fm e - target e| ≤ D)
    (hfv : ∀ e, moment2 p (F e) (fm e) ≤ 8 * B * L * D)
    (hnv : ∀ w, moment2 p (N w) (nm w) ≤ L / 2)
    (hxm : ∀ h,
      (∀ v, 4 * B * L ≤ Z v h) →
      (∀ e, |F e h - target e| ≤ H) →
      (∀ w, |N w h - nm w| ≤ R) →
      ∀ j, |xm h j - truth j| ≤ bias L H R)
    (hxv : ∀ h,
      (∀ v, 4 * B * L ≤ Z v h) →
      (∀ e, |F e h - target e| ≤ H) →
      (∀ w, |N w h - nm w| ≤ R) →
      ∀ j, moment2 (q h) (X h j) (xm h j) ≤ C / B) :
    mixtureMass p q (fun h ω =>
      (∃ v, Z v h < 4 * B * L) ∨
      (∃ j, bias L H R + s < |X h j ω - truth j|))
      ≤ finiteRisk n B L D H R C s := by
  classical
  let good : Η → Prop := fun h =>
    (∀ v, 4 * B * L ≤ Z v h) ∧
    (∀ e, |F e h - target e| ≤ H) ∧
    (∀ w, |N w h - nm w| ≤ R)
  have hbad : mass p (fun h => ¬good h) ≤
      3 * n * D / (B * L) + 512 * n ^ 2 * B ^ 2 * L * D / H ^ 2 +
      n ^ 2 * B * L / R ^ 2 := by
    have hsub : ∀ h, ¬good h →
        (∃ v, Z v h < 4 * B * L) ∨
        (∃ e, H < |F e h - target e|) ∨
        (∃ w, R < |N w h - nm w|) := by
      intro h hg
      simp only [good, not_and_or, not_forall, not_le] at hg
      exact hg
    have hm := mass_mono p hsub
    have hu := mass_union3_le p
      (fun h => ∃ v, Z v h < 4 * B * L)
      (fun h => ∃ e, H < |F e h - target e|)
      (fun h => ∃ w, R < |N w h - nm w|)
    have h0 := root_tail p Z zm n B L D hB hL hD hVcard hzm hzv
    have h1 := endpoint_tail p F fm target n B L D H hB hL hD hH hDH hEcard hfm hfv
    have h2 := survival_tail p N nm n B L R (le_of_lt hL) hR hWcard hnv
    linarith
  have hbound : ∀ h, good h →
      mass (q h) (fun ω =>
        (∃ v, Z v h < 4 * B * L) ∨
        (∃ j, bias L H R + s < |X h j ω - truth j|))
      ≤ C * n ^ 2 / (B * s ^ 2) := by
    intro h hg
    rcases hg with ⟨hg0, hg1, hg2⟩
    have hnone : ¬∃ v, Z v h < 4 * B * L := by
      rintro ⟨v, hv⟩
      exact (not_lt_of_ge (hg0 v)) hv
    have ha : 0 ≤ bias L H R := by unfold bias; positivity
    have ht := finite_union_concentration (q h) (X h) (xm h) truth
      (bias L H R) s (C / B) ha hs (hxm h hg0 hg1 hg2) (hxv h hg0 hg1 hg2)
    simp only [hnone, false_or]
    calc
      _ ≤ (Fintype.card P : ℝ) * ((C / B) / s ^ 2) := ht
      _ ≤ n ^ 2 * ((C / B) / s ^ 2) :=
        mul_le_mul_of_nonneg_right hPcard (by positivity)
      _ = C * n ^ 2 / (B * s ^ 2) := by field_simp [ne_of_gt hB, ne_of_gt hs] <;> ring
  have hmix := finite_mixture_event_bound p q good _
    (C * n ^ 2 / (B * s ^ 2)) (by positivity) hbound
  unfold finiteRisk
  linarith

end CriticalHeight
