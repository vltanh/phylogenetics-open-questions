import CriticalHeight.DiscreteDefs
import CriticalHeight.Probability

noncomputable section
open scoped BigOperators Classical

namespace CriticalHeight

theorem discrete_indicator_summable {Ω : Type*} (p : DiscreteLaw Ω) (A : Ω → Prop) :
    Summable (fun ω => if A ω then p.weight ω else 0) := by
  classical
  apply Summable.of_nonneg_of_le _ _ p.summable
  · intro ω
    split_ifs
    · exact p.nonneg ω
    · exact le_rfl
  · intro ω
    split_ifs
    · exact le_rfl
    · exact p.nonneg ω

theorem discrete_mass_nonneg {Ω : Type*} (p : DiscreteLaw Ω) (A : Ω → Prop) :
    0 ≤ discreteMass p A := by
  classical
  apply tsum_nonneg
  intro ω
  split_ifs
  · exact p.nonneg ω
  · exact le_rfl

theorem discrete_mass_le_one {Ω : Type*} (p : DiscreteLaw Ω) (A : Ω → Prop) :
    discreteMass p A ≤ 1 := by
  classical
  rw [← p.total]
  apply (discrete_indicator_summable p A).tsum_le_tsum _ p.summable
  intro ω
  split_ifs
  · exact le_rfl
  · exact p.nonneg ω

theorem discrete_mass_mono {Ω : Type*} (p : DiscreteLaw Ω) {A B : Ω → Prop}
    (h : ∀ ω, A ω → B ω) : discreteMass p A ≤ discreteMass p B := by
  classical
  apply (discrete_indicator_summable p A).tsum_le_tsum _ (discrete_indicator_summable p B)
  intro ω
  by_cases ha : A ω
  · simp [ha, h ω ha]
  · by_cases hb : B ω
    · simpa [ha, hb] using p.nonneg ω
    · simp [ha, hb]

theorem discrete_mass_or_le {Ω : Type*} (p : DiscreteLaw Ω) (A B : Ω → Prop) :
    discreteMass p (fun ω => A ω ∨ B ω) ≤ discreteMass p A + discreteMass p B := by
  classical
  have hA := discrete_indicator_summable p A
  have hB := discrete_indicator_summable p B
  change (∑' ω, if A ω ∨ B ω then p.weight ω else 0) ≤
    (∑' ω, if A ω then p.weight ω else 0) + (∑' ω, if B ω then p.weight ω else 0)
  rw [← hA.tsum_add hB]
  apply (discrete_indicator_summable p _).tsum_le_tsum _ (hA.add hB)
  intro ω
  by_cases ha : A ω <;> by_cases hb : B ω <;> simp [ha, hb, p.nonneg ω]

theorem discrete_mass_union3_le {Ω : Type*} (p : DiscreteLaw Ω) (A B C : Ω → Prop) :
    discreteMass p (fun ω => A ω ∨ B ω ∨ C ω) ≤
      discreteMass p A + discreteMass p B + discreteMass p C := by
  have h := discrete_mass_or_le p A (fun ω => B ω ∨ C ω)
  have k := discrete_mass_or_le p B C
  linarith

theorem discrete_mass_exists_le {Ω J : Type*} [Fintype J]
    (p : DiscreteLaw Ω) (A : J → Ω → Prop) :
    discreteMass p (fun ω => ∃ j, A j ω) ≤ ∑ j, discreteMass p (A j) := by
  classical
  have hs : ∀ j ∈ (Finset.univ : Finset J),
      Summable (fun ω => if A j ω then p.weight ω else 0) := by
    intro j _
    exact discrete_indicator_summable p (A j)
  have ht := Summable.tsum_finsetSum hs
  change (∑' ω, if ∃ j, A j ω then p.weight ω else 0) ≤
    ∑ j, ∑' ω, if A j ω then p.weight ω else 0
  rw [← ht]
  apply (discrete_indicator_summable p _).tsum_le_tsum _ (summable_sum hs)
  intro ω
  by_cases h : ∃ j, A j ω
  · obtain ⟨j, hj⟩ := h
    simp only [if_pos ⟨j, hj⟩]
    calc
      p.weight ω = (if A j ω then p.weight ω else 0) := by simp [hj]
      _ ≤ ∑ i, if A i ω then p.weight ω else 0 := by
        apply Finset.single_le_sum
        · intro i _
          split_ifs
          · exact p.nonneg ω
          · exact le_rfl
        · exact Finset.mem_univ j
  · simp only [if_neg h]
    exact Finset.sum_nonneg fun i _ => by
      split_ifs
      · exact p.nonneg ω
      · exact le_rfl

theorem discrete_chebyshev {Ω : Type*} (p : DiscreteLaw Ω)
    (X : Ω → ℝ) (m r V : ℝ) (hr : 0 < r)
    (hV : discreteMomentBound p X m V) :
    discreteMass p (fun ω => r ≤ |X ω - m|) ≤ V / r ^ 2 := by
  classical
  obtain ⟨v, hv, hvV⟩ := hV
  have hs := discrete_indicator_summable p (fun ω => r ≤ |X ω - m|)
  have hm : discreteMass p (fun ω => r ≤ |X ω - m|) * r ^ 2 ≤ v := by
    rw [discreteMass, ← hs.tsum_mul_right, ← hv.tsum_eq]
    apply (hs.mul_right (r ^ 2)).tsum_le_tsum _ hv.summable
    intro ω
    by_cases h : r ≤ |X ω - m|
    · simp only [if_pos h]
      apply mul_le_mul_of_nonneg_left _ (p.nonneg ω)
      nlinarith [sq_abs (X ω - m),
        mul_nonneg (sub_nonneg.mpr h)
          (add_nonneg (abs_nonneg (X ω - m)) (le_of_lt hr))]
    · simp only [if_neg h, zero_mul]
      exact mul_nonneg (p.nonneg ω) (sq_nonneg _)
  exact (le_div_iff₀ (sq_pos_of_pos hr)).2 (hm.trans hvV)

theorem discrete_shifted_chebyshev {Ω : Type*} (p : DiscreteLaw Ω)
    (X : Ω → ℝ) (m target a s V : ℝ) (hs : 0 < s)
    (hbias : |m - target| ≤ a) (hV : discreteMomentBound p X m V) :
    discreteMass p (fun ω => a + s < |X ω - target|) ≤ V / s ^ 2 := by
  have hsub : ∀ ω, a + s < |X ω - target| → s ≤ |X ω - m| := by
    intro ω h
    have ht : |X ω - target| ≤ |X ω - m| + |m - target| := by
      simpa [sub_add_sub_cancel] using abs_add_le (X ω - m) (m - target)
    linarith
  exact (discrete_mass_mono p hsub).trans (discrete_chebyshev p X m s V hs hV)

theorem discrete_union_concentration {Ω J : Type*} [Fintype J]
    (p : DiscreteLaw Ω) (X : J → Ω → ℝ) (m target : J → ℝ)
    (a s V : ℝ) (hs : 0 < s) (hbias : ∀ j, |m j - target j| ≤ a)
    (hV : ∀ j, discreteMomentBound p (X j) (m j) V) :
    discreteMass p (fun ω => ∃ j, a + s < |X j ω - target j|) ≤
      (Fintype.card J : ℝ) * (V / s ^ 2) := by
  calc
    _ ≤ ∑ j, discreteMass p (fun ω => a + s < |X j ω - target j|) :=
      discrete_mass_exists_le p _
    _ ≤ ∑ _j : J, V / s ^ 2 := Finset.sum_le_sum fun j _ =>
      discrete_shifted_chebyshev p (X j) (m j) (target j) a s V hs (hbias j) (hV j)
    _ = (Fintype.card J : ℝ) * (V / s ^ 2) := by simp

theorem discrete_mixture_event_bound {Η : Type*} {Σ : Η → Type*}
    [∀ h, Fintype (Σ h)] (p : DiscreteLaw Η) (q : ∀ h, Law (Σ h))
    (good : Η → Prop) (A : ∀ h, Σ h → Prop) (b : ℝ) (hb : 0 ≤ b)
    (hgood : ∀ h, good h → mass (q h) (A h) ≤ b) :
    discreteMixtureMass p q A ≤ discreteMass p (fun h => ¬good h) + b := by
  classical
  have hL : Summable (fun h => p.weight h * mass (q h) (A h)) := by
    apply Summable.of_nonneg_of_le _ _ p.summable
    · intro h
      exact mul_nonneg (p.nonneg h) (mass_nonneg (q h) (A h))
    · intro h
      simpa using mul_le_mul_of_nonneg_left (mass_le_one (q h) (A h)) (p.nonneg h)
  have hi := discrete_indicator_summable p (fun h => ¬good h)
  have hc := p.summable.mul_right b
  have hpoint : ∀ h, p.weight h * mass (q h) (A h) ≤
      (if ¬good h then p.weight h else 0) + p.weight h * b := by
    intro h
    by_cases hg : good h
    · simpa [hg] using mul_le_mul_of_nonneg_left (hgood h hg) (p.nonneg h)
    · have h1 := mul_le_mul_of_nonneg_left (mass_le_one (q h) (A h)) (p.nonneg h)
      have h2 := mul_nonneg (p.nonneg h) hb
      simp only [if_pos hg]
      nlinarith
  calc
    _ ≤ ∑' h, (if ¬good h then p.weight h else 0) + p.weight h * b :=
      hL.tsum_le_tsum hpoint (hi.add hc)
    _ = discreteMass p (fun h => ¬good h) + b := by
      rw [hi.tsum_add hc, p.summable.tsum_mul_right, p.total, one_mul]

end CriticalHeight
