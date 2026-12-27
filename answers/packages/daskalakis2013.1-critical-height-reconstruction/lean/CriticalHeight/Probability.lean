import CriticalHeight.Defs

noncomputable section

namespace CriticalHeight

variable {Ω : Type*} [Fintype Ω]

theorem mean_nonneg (p : Law Ω) {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) :
    0 ≤ mean p X := by
  exact Finset.sum_nonneg fun ω _ => mul_nonneg (p.nonneg ω) (hX ω)

theorem mean_const (p : Law Ω) (c : ℝ) : mean p (fun _ => c) = c := by
  simp [mean, ← Finset.sum_mul, p.total]

theorem mean_add (p : Law Ω) (X Y : Ω → ℝ) :
    mean p (fun ω => X ω + Y ω) = mean p X + mean p Y := by
  simp [mean, mul_add, Finset.sum_add_distrib]

theorem mean_sub (p : Law Ω) (X Y : Ω → ℝ) :
    mean p (fun ω => X ω - Y ω) = mean p X - mean p Y := by
  simp [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_mul_const (p : Law Ω) (X : Ω → ℝ) (c : ℝ) :
    mean p (fun ω => X ω * c) = mean p X * c := by
  rw [mean, mean, Finset.sum_mul]
  simp only [mul_assoc]

theorem mean_mono (p : Law Ω) {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) :
    mean p X ≤ mean p Y := by
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (p.nonneg ω)

theorem mass_nonneg (p : Law Ω) (A : Ω → Prop) : 0 ≤ mass p A := by
  classical
  exact Finset.sum_nonneg fun ω _ => by
    by_cases h : A ω
    · simpa [h] using p.nonneg ω
    · simp [h]

theorem mass_le_one (p : Law Ω) (A : Ω → Prop) : mass p A ≤ 1 := by
  classical
  rw [← p.total]
  apply Finset.sum_le_sum
  intro ω _
  by_cases h : A ω
  · simp [h]
  · simpa [h] using p.nonneg ω

theorem mass_mono (p : Law Ω) {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) :
    mass p A ≤ mass p B := by
  classical
  apply Finset.sum_le_sum
  intro ω _
  by_cases ha : A ω
  · simp [ha, h ω ha]
  · by_cases hb : B ω
    · simpa [ha, hb] using p.nonneg ω
    · simp [ha, hb]

theorem mass_or_le (p : Law Ω) (A B : Ω → Prop) :
    mass p (fun ω => A ω ∨ B ω) ≤ mass p A + mass p B := by
  classical
  rw [mass, mass, mass, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  by_cases ha : A ω <;> by_cases hb : B ω <;>
    simp [ha, hb, p.nonneg ω]

theorem mass_union3_le (p : Law Ω) (A B C : Ω → Prop) :
    mass p (fun ω => A ω ∨ B ω ∨ C ω) ≤ mass p A + mass p B + mass p C := by
  have h := mass_or_le p A (fun ω => B ω ∨ C ω)
  have k := mass_or_le p B C
  linarith

theorem mass_exists_le {J : Type*} [Fintype J] (p : Law Ω) (A : J → Ω → Prop) :
    mass p (fun ω => ∃ j, A j ω) ≤ ∑ j, mass p (A j) := by
  classical
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  by_cases h : ∃ j, A j ω
  · rw [if_pos h]
    obtain ⟨j, hj⟩ := h
    calc
      p.weight ω = (if A j ω then p.weight ω else 0) := by simp [hj]
      _ ≤ ∑ i, if A i ω then p.weight ω else 0 :=
        Finset.single_le_sum (f := fun i => if A i ω then p.weight ω else 0)
          (fun i _ => by split_ifs <;> first | exact p.nonneg ω | exact le_rfl)
          (Finset.mem_univ j)
  · simp only [if_neg h]
    exact Finset.sum_nonneg fun i _ => by
      split_ifs
      · exact p.nonneg ω
      · exact le_rfl

theorem moment2_nonneg (p : Law Ω) (X : Ω → ℝ) (m : ℝ) :
    0 ≤ moment2 p X m := mean_nonneg p (fun ω => sq_nonneg (X ω - m))

theorem finite_chebyshev (p : Law Ω) (X : Ω → ℝ) (m r : ℝ) (hr : 0 < r) :
    mass p (fun ω => r ≤ |X ω - m|) ≤ moment2 p X m / r ^ 2 := by
  classical
  have hm : mass p (fun ω => r ≤ |X ω - m|) * r ^ 2 ≤ moment2 p X m := by
    unfold mass moment2 mean
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro ω _
    by_cases h : r ≤ |X ω - m|
    · simp only [if_pos h]
      apply mul_le_mul_of_nonneg_left _ (p.nonneg ω)
      nlinarith [sq_abs (X ω - m),
        mul_nonneg (sub_nonneg.mpr h)
          (add_nonneg (abs_nonneg (X ω - m)) (le_of_lt hr))]
    · simp only [if_neg h, zero_mul]
      exact mul_nonneg (p.nonneg ω) (sq_nonneg _)
  exact (le_div_iff₀ (sq_pos_of_pos hr)).2 hm

theorem finite_shifted_chebyshev (p : Law Ω) (X : Ω → ℝ)
    (m target a s v : ℝ) (ha : 0 ≤ a) (hs : 0 < s)
    (hbias : |m - target| ≤ a) (hv : moment2 p X m ≤ v) :
    mass p (fun ω => a + s < |X ω - target|) ≤ v / s ^ 2 := by
  have hsub : ∀ ω, a + s < |X ω - target| → s ≤ |X ω - m| := by
    intro ω h
    have ht : |X ω - target| ≤ |X ω - m| + |m - target| := by
      simpa [sub_add_sub_cancel] using abs_add_le (X ω - m) (m - target)
    linarith
  calc
    mass p (fun ω => a + s < |X ω - target|)
        ≤ mass p (fun ω => s ≤ |X ω - m|) := mass_mono p hsub
    _ ≤ moment2 p X m / s ^ 2 := finite_chebyshev p X m s hs
    _ ≤ v / s ^ 2 := div_le_div_of_nonneg_right hv (sq_nonneg s)

theorem finite_union_concentration {J : Type*} [Fintype J]
    (p : Law Ω) (X : J → Ω → ℝ) (m target : J → ℝ)
    (a s v : ℝ) (ha : 0 ≤ a) (hs : 0 < s)
    (hbias : ∀ j, |m j - target j| ≤ a)
    (hv : ∀ j, moment2 p (X j) (m j) ≤ v) :
    mass p (fun ω => ∃ j, a + s < |X j ω - target j|)
      ≤ (Fintype.card J : ℝ) * (v / s ^ 2) := by
  calc
    mass p (fun ω => ∃ j, a + s < |X j ω - target j|)
        ≤ ∑ j, mass p (fun ω => a + s < |X j ω - target j|) :=
      mass_exists_le p _
    _ ≤ ∑ _j : J, v / s ^ 2 := Finset.sum_le_sum fun j _ =>
      finite_shifted_chebyshev p (X j) (m j) (target j) a s v ha hs (hbias j) (hv j)
    _ = (Fintype.card J : ℝ) * (v / s ^ 2) := by simp

theorem finite_mixture_concentration {Η Ξ J : Type*}
    [Fintype Η] [Fintype Ξ] [Fintype J]
    (p : Law Η) (q : Η → Law Ξ) (good : Η → Prop)
    (X : Η → J → Ξ → ℝ) (m : Η → J → ℝ) (target : J → ℝ)
    (a s v : ℝ) (ha : 0 ≤ a) (hs : 0 < s) (hv0 : 0 ≤ v)
    (hbias : ∀ h, good h → ∀ j, |m h j - target j| ≤ a)
    (hv : ∀ h, good h → ∀ j, moment2 (q h) (X h j) (m h j) ≤ v) :
    mixtureMass p q (fun h ω => ∃ j, a + s < |X h j ω - target j|)
      ≤ mass p (fun h => ¬ good h) + (Fintype.card J : ℝ) * (v / s ^ 2) := by
  classical
  let b : ℝ := (Fintype.card J : ℝ) * (v / s ^ 2)
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hp : ∀ h, mass (q h) (fun ω => ∃ j, a + s < |X h j ω - target j|)
      ≤ (if ¬ good h then 1 else 0) + b := by
    intro h
    by_cases hg : good h
    · simpa [hg, b] using finite_union_concentration (q h) (X h) (m h)
        target a s v ha hs (hbias h hg) (hv h hg)
    · have hm := mass_le_one (q h) (fun ω => ∃ j, a + s < |X h j ω - target j|)
      simpa [hg] using hm.trans (by linarith : (1 : ℝ) ≤ 1 + b)
  have h := mean_mono p hp
  change mean p (fun h => mass (q h) (fun ω => ∃ j, a + s < |X h j ω - target j|)) ≤ _
  calc
    _ ≤ mean p (fun h => (if ¬ good h then 1 else 0) + b) := h
    _ = mass p (fun h => ¬ good h) + b := by
      rw [mean_add, mean_const]
      congr 1
      unfold mean mass
      apply Finset.sum_congr rfl
      intro h _
      by_cases hg : good h <;> simp [hg]

theorem finite_mixture_event_bound {Η Ξ : Type*} [Fintype Η] [Fintype Ξ]
    (p : Law Η) (q : Η → Law Ξ) (good : Η → Prop)
    (A : Η → Ξ → Prop) (b : ℝ) (hb : 0 ≤ b)
    (hgood : ∀ h, good h → mass (q h) (A h) ≤ b) :
    mixtureMass p q A ≤ mass p (fun h => ¬ good h) + b := by
  classical
  have hp : ∀ h, mass (q h) (A h) ≤ (if ¬good h then 1 else 0) + b := by
    intro h
    by_cases hg : good h
    · simpa [hg] using hgood h hg
    · have h1 := mass_le_one (q h) (A h)
      simpa [hg] using h1.trans (by linarith : (1 : ℝ) ≤ 1 + b)
  calc
    mixtureMass p q A ≤ mean p (fun h => (if ¬good h then 1 else 0) + b) :=
      mean_mono p hp
    _ = mass p (fun h => ¬good h) + b := by
      rw [mean_add, mean_const]
      congr 1
      unfold mean mass
      apply Finset.sum_congr rfl
      intro h _
      by_cases hg : good h <;> simp [hg]

end CriticalHeight
