module

public import Discordance.Transport

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace Discordance.Proof

variable {T : Type*} [Fintype T]

lemma mandatory_total (a b : T → ℝ) (ha : probLaw a) (hb : probLaw b) (R γ : ℝ) :
    ∑ i, mandatory R γ a b i = 1 - R := by
  simp only [mandatory, ← mul_sum, sum_add_distrib, ha.2, hb.2]
  ring

lemma mandatory_nonneg (a b : T → ℝ) (ha : probLaw a) (hb : probLaw b)
    {R γ : ℝ} (hR : R ≤ 1) (hγ : 0 ≤ γ ∧ γ ≤ 1) (i : T) :
    0 ≤ mandatory R γ a b i :=
  mul_nonneg (sub_nonneg.mpr hR)
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hγ.2) (ha.1 i)) (mul_nonneg hγ.1 (hb.1 i)))

lemma mandatory_mono (a b : T → ℝ) (ha : probLaw a) (hb : probLaw b)
    {r R γ : ℝ} (h : r ≤ R) (hγ : 0 ≤ γ ∧ γ ≤ 1) (i : T) :
    mandatory R γ a b i ≤ mandatory r γ a b i :=
  mul_le_mul_of_nonneg_right (sub_le_sub_left h _)
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hγ.2) (ha.1 i)) (mul_nonneg hγ.1 (hb.1 i)))

/-- `thm:sharp` The minimum mismatch at a fixed exchange fraction is the mandatory excess. -/
theorem sharp_bounded_exchange {T : Type*} [Fintype T] [DecidableEq T]
    (a b p : T → ℝ) (ha : probLaw a) (hb : probLaw b) (hp : probLaw p)
    {R γ E : ℝ} (hR : 0 ≤ R ∧ R < 1) (hγ : 0 ≤ γ ∧ γ ≤ 1) :
    (∃ ρ : ℝ, ∃ c : T → ℝ, ∃ x : T → T → ℝ,
      (0 ≤ ρ ∧ ρ ≤ R) ∧ probLaw c ∧ coupling x (observedTruth ρ γ a b c) p ∧
      mismatch x ≤ E) ↔ positiveExcess (mandatory R γ a b) p ≤ E := by
  constructor
  · rintro ⟨ρ, c, x, hρ, hc, hx, hm⟩
    refine (coupling_mismatch_lower _ _ _ _ hx ?_).trans hm
    intro i
    exact (mandatory_mono a b ha hb hρ.2 hγ i).trans
      (le_add_of_nonneg_right (mul_nonneg hρ.1 (hc.1 i)))
  · intro h
    let k := mandatory R γ a b
    have htot : ∑ i, k i = 1 - R := mandatory_total a b ha hb _ _
    obtain ⟨q, x, hq, hx, hcost⟩ := attain_mandatory_mismatch k p hp
      (mandatory_nonneg a b ha hb hR.2.le hγ) (htot.trans_le (sub_le_self _ hR.1))
    have hs : ∑ i, (q i - k i) = R := by
      rw [sum_sub_distrib, htot, (coupling_total hx hp).2]
      ring
    obtain ⟨c, hc, hn⟩ := normalize_mass (fun i => q i - k i) p
      (fun i => sub_nonneg.mpr (hq i)) hp hs
    refine ⟨R, c, x, ⟨hR.1, le_rfl⟩, hc, ?_, hcost.trans_le h⟩
    have he : observedTruth R γ a b c = q := by
      funext i
      change k i + R * c i = _
      rw [hn]
      ring
    rw [he]
    exact hx

/-- `prop:binary` A binary mismatch lies in the unit interval and is the largest positive deficit. -/
theorem binary_cost {p m R : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hm : 0 ≤ m ∧ m ≤ 1)
    (hR : 0 ≤ R ∧ R ≤ 1) :
    let u := (1 - R) * m - p
    let v := (1 - R) * (1 - m) - (1 - p)
    max 0 u + max 0 v = max 0 (max u v) ∧ max 0 (max u v) ∈ Set.Icc (0 : ℝ) 1 := by
  have hr := hR.1
  intro u v
  have huv : u + v = -R := by dsimp [u, v]; ring
  have hmax : max 0 u + max 0 v = max 0 (max u v) := by
    rcases le_total u v with h | h
    · rw [max_eq_left (show u ≤ 0 by linarith), zero_add, max_eq_right h]
    · rw [max_eq_left (show v ≤ 0 by linarith), add_zero, max_eq_left h]
  refine ⟨hmax, le_max_left _ _, max_le zero_le_one (max_le ?_ ?_)⟩
  · dsimp [u]
    nlinarith [hp.1, hm.1, hm.2]
  · dsimp [v]
    nlinarith [hp.2, hm.1, hm.2, mul_nonneg hr (sub_nonneg.mpr hm.2)]

/-- `prop:binary` For binary calls, the feasibility test reduces to scalar inequalities. -/
theorem binary_concordance_interval {p m R E : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1) (hm : 0 ≤ m ∧ m ≤ 1)
    (hR : 0 ≤ R ∧ R ≤ 1) (hE : 0 ≤ E) :
    max 0 ((1 - R) * m - p) + max 0 ((1 - R) * (1 - m) - (1 - p)) ≤ E ↔
    p - R - E ≤ (1 - R) * m ∧ (1 - R) * m ≤ p + E := by
  have hmax := (binary_cost hp hm hR).1
  rw [hmax, max_le_iff, max_le_iff, and_iff_right hE]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

lemma interpolation_bound (a b p : T → ℝ) {R E l u s : ℝ}
    (hl : positiveExcess (mandatory R l a b) p ≤ E)
    (hu : positiveExcess (mandatory R u a b) p ≤ E)
    (hs : 0 ≤ s ∧ s ≤ 1) :
    positiveExcess (mandatory R ((1-s)*l+s*u) a b) p ≤ E := by
  let x := fun t i => mandatory R t a b i - p i
  have h₀ := sub_nonneg.mpr hs.2
  calc
    _ ≤ ∑ i, ((1-s) * max 0 (x l i) + s * max 0 (x u i)) := by
      refine sum_le_sum fun i _ => max_le ?_ ?_
      · exact add_nonneg (mul_nonneg h₀ (le_max_left _ _)) (mul_nonneg hs.1 (le_max_left _ _))
      · have he : x ((1-s)*l+s*u) i = (1-s)*x l i + s*x u i := by dsimp [x,mandatory]; ring
        exact he.trans_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) h₀)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hs.1))
    _ ≤ (1-s) * E + s * E := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hl h₀) (mul_le_mul_of_nonneg_left hu hs.1)
    _ = E := by ring

/-- `thm:sharp` Every nonempty feasible set is closed and contains all intermediate fractions. -/
theorem exchange_interval (a b p : T → ℝ) (R E : ℝ) :
    let F := {g : ℝ | (0 ≤ g ∧ g ≤ 1) ∧ positiveExcess (mandatory R g a b) p ≤ E}
    F.Nonempty → ∃ l u, l ≤ u ∧ F = Set.Icc l u := by
  intro F h
  have hc : IsCompact F := by
    change IsCompact (Set.Icc (0:ℝ) 1 ∩ {g | positiveExcess (mandatory R g a b) p ≤ E})
    apply isCompact_Icc.inter_right
    apply isClosed_le _ continuous_const
    unfold positiveExcess mandatory
    exact continuous_finsetSum _ (fun i _ => by fun_prop)
  obtain ⟨l, hl, hmin⟩ := hc.exists_isLeast h
  obtain ⟨u, hu, hmax⟩ := hc.exists_isGreatest h
  have hlu := hmin hu
  refine ⟨l, u, hlu, Set.ext fun g => ⟨fun hg => ⟨hmin hg, hmax hg⟩, fun hg => ?_⟩⟩
  rcases hlu.eq_or_lt with he | he
  · rwa [show g = l from le_antisymm (hg.2.trans he.ge) hg.1]
  · have hpos := sub_pos.mpr he
    have hs : 0 ≤ (g-l)/(u-l) ∧ (g-l)/(u-l) ≤ 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hg.1) hpos.le,
        (div_le_iff₀ hpos).mpr (by linarith [hg.2])⟩
    have hmix : (1-(g-l)/(u-l))*l+(g-l)/(u-l)*u = g := by field_simp; ring
    refine ⟨⟨hl.1.1.trans hg.1, hg.2.trans hu.1.2⟩, ?_⟩
    have hb := interpolation_bound a b p hl.2 hu.2 hs
    rwa [hmix] at hb

end Discordance.Proof
