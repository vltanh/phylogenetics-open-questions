import DivergingKmers.BoundaryProbability
import DivergingKmers.Realization

/-! The estimator as an actual function of two count vectors.

Its corrected lag features select the negative-flow suffix, when one exists.
Uniqueness follows from `negative_flow_suffix`. The deterministic equality with
the finite-sample statistic and the complete iid-pair risk bound are proved below;
no decoder, covariance, or mean-square assertion is a hypothesis.

-/

noncomputable section
open scoped BigOperators
namespace DivergingKmers

def boundaryCollision {m : ℕ} (x : Fin m → Bool) (h : ℕ) : Prop :=
  block (extendSample x) 0 h = block (extendSample x) (m - h) h

def wordSpectrum {m : ℕ} (x : Fin m → Bool) (h : ℕ) :
    (Fin (h + 1) → Bool) → ℕ := spectrum (extendSample x) m (h + 1)

def decodedLagFeature {h R : ℕ} (hR : R ≤ h)
    (c : (Fin (h + 1) → Bool) → ℕ) (r : Fin R) : ℝ :=
  if ht : ∃ t : Fin h → Bool, flow c t = -1 then
    recoveredLagFeature c (Classical.choose ht) R (r.val + 1) hR (by omega)
  else 0

def decodedAverage {L R h : ℕ} (hR : R ≤ h)
    (c d : (Fin (h + 1) → Bool) → ℕ) : ℝ :=
  (∑ r : Fin R, decodedLagFeature hR c r * decodedLagFeature hR d r) /
    ((R : ℝ) * L)

def decodedPair {L R h : ℕ} (hR : R ≤ h)
    (z : Fin (L + R) → Bool × Bool) : ℝ :=
  decodedAverage (L := L) hR
    (wordSpectrum (fun i => (z i).1) h)
    (wordSpectrum (fun i => (z i).2) h)

/-- Ambiguous endpoints are detectable from the count vector alone. -/
theorem boundaryCollision_iff_zero_flow {m : ℕ} (x : Fin m → Bool) (h : ℕ) :
    boundaryCollision x h ↔ ∀ v : Fin h → Bool, flow (wordSpectrum x h) v = 0 := by
  exact (zero_flow_iff (extendSample x) m h).symm

/-- The decoder's actual negative-flow test fails exactly on the boundary event. -/
theorem boundaryCollision_iff_no_negative_flow {m : ℕ} (x : Fin m → Bool) (h : ℕ) :
    boundaryCollision x h ↔ ¬∃ v : Fin h → Bool, flow (wordSpectrum x h) v = -1 := by
  constructor
  · intro hx ⟨v, hv⟩
    have hz := (boundaryCollision_iff_zero_flow x h).mp hx v
    omega
  · intro hn
    by_contra hx
    apply hn
    refine ⟨block (extendSample x) (m - h) h, ?_⟩
    exact (negative_flow_iff (extendSample x) m h _ hx).mpr rfl

theorem boundaryCollision_periodic (a h : ℕ) (x : Fin (a + h) → Bool) :
    boundaryCollision x h ↔ PeriodicWord a h x := by
  rw [periodic_iff_endpoints]
  have hfirst : block (extendSample x) 0 h =
      (fun i : Fin h => x ⟨i.val, by omega⟩) := by
    funext i
    have hi : i.val < a + h := by omega
    simp [block, extendSample, hi]
  have hlast : block (extendSample x) ((a + h) - h) h =
      (fun i : Fin h => x ⟨a + i.val, by omega⟩) := by
    funext i
    have hi : a + i.val < a + h := by omega
    simp [block, extendSample, hi]
  unfold boundaryCollision
  rw [hfirst, hlast]

theorem uniform_boundary_mass (m h : ℕ) (hm : h < m) :
    eventMass (uniformWordLaw m) (fun x => boundaryCollision x h) =
      1 / (2 : ℝ)^h := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, m = a + h := ⟨m - h, by omega⟩
  have ha : 0 < a := by omega
  simp_rw [boundaryCollision_periodic]
  exact uniform_periodic_mass ha

theorem pair_boundary_mass_bound (L R h : ℕ) (hm : h < L + R)
    (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) :
    eventMass (pairIID ρ hρ0 hρ1)
      (fun z : Fin (L + R) → Bool × Bool =>
        boundaryCollision (fun i => (z i).1) h ∨
        boundaryCollision (fun i => (z i).2) h) ≤ 2 / (2 : ℝ)^h := by
  have hu := event_union (pairIID ρ hρ0 hρ1)
    (fun z : Fin (L + R) → Bool × Bool => boundaryCollision (fun i => (z i).1) h)
    (fun z : Fin (L + R) → Bool × Bool => boundaryCollision (fun i => (z i).2) h)
  have hl := pairIID_left_event (L + R) ρ hρ0 hρ1 (fun x => boundaryCollision x h)
  have hr := pairIID_right_event (L + R) ρ hρ0 hρ1 (fun x => boundaryCollision x h)
  rw [hl, hr, uniform_boundary_mass (L + R) h hm] at hu
  calc
    _ ≤ 1 / (2 : ℝ)^h + 1 / (2 : ℝ)^h := hu
    _ = _ := by ring

theorem decodedLagFeature_eq {L R h : ℕ} (hR : R ≤ h) (hm : h < L + R)
    (x : Fin (L + R) → Bool) (hx : ¬boundaryCollision x h) (r : Fin R) :
    decodedLagFeature hR (wordSpectrum x h) r = finiteLag x r := by
  have hne : block (extendSample x) 0 h ≠
      block (extendSample x) ((L + R) - h) h := hx
  have he : ∃ t : Fin h → Bool, flow (wordSpectrum x h) t = -1 := by
    refine ⟨block (extendSample x) ((L + R) - h) h, ?_⟩
    exact (negative_flow_iff (extendSample x) (L + R) h _ hne).mpr rfl
  unfold decodedLagFeature
  rw [dif_pos he]
  have hrec := recovered_feature_eq (extendSample x) (L + R) h R (r.val + 1)
    hm hR (by omega) (Classical.choose he) (Classical.choose_spec he)
  have hlen : (L + R) - R = L := by omega
  rw [hlen] at hrec
  exact hrec.trans (finiteLag_eq_lagSum x r).symm

theorem decodedPair_eq_actual {L R h : ℕ} (hR : R ≤ h) (hm : h < L + R)
    (z : Fin (L + R) → Bool × Bool)
    (hx : ¬boundaryCollision (fun i => (z i).1) h)
    (hy : ¬boundaryCollision (fun i => (z i).2) h) :
    decodedPair hR z = actualAverage z := by
  unfold decodedPair decodedAverage actualAverage
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [decodedLagFeature_eq hR hm _ hx, decodedLagFeature_eq hR hm _ hy]
  rfl

/-- Complete risk bound for the count-only pair estimator, including explicit
boundary failure. The underlying measure is the normalized finite iid pair law. -/
theorem decoded_pair_risk (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L R h : ℕ) (hL : 0 < L) (hRpos : 0 < R) (hR : R ≤ h)
    (hm : h < L + R) (ε : ℝ) (hε : 0 < ε) :
    eventMass (pairIID (I := Fin (L + R)) ρ (by linarith) hρ1)
      (fun z =>
        (boundaryCollision (fun i => (z i).1) h ∨
          boundaryCollision (fun i => (z i).2) h) ∨
        ε ≤ |max 0 (min 1 (decodedPair hR z)) - ρ^2|) ≤
      2 / (2 : ℝ)^h + (3/(R : ℝ) + 4/(L : ℝ)) / ε^2 := by
  let P := pairIID (I := Fin (L + R)) ρ (by linarith) hρ1
  let bad : (Fin (L + R) → Bool × Bool) → Prop := fun z =>
    boundaryCollision (fun i => (z i).1) h ∨
    boundaryCollision (fun i => (z i).2) h
  have hsub : ∀ z, (bad z ∨ ε ≤ |max 0 (min 1 (decodedPair hR z)) - ρ^2|) →
      (bad z ∨ ε ≤ |max 0 (min 1 (actualAverage z)) - ρ^2|) := by
    intro z hz
    by_cases hb : bad z
    · exact Or.inl hb
    · have hx : ¬boundaryCollision (fun i => (z i).1) h := fun h => hb (Or.inl h)
      have hy : ¬boundaryCollision (fun i => (z i).2) h := fun h => hb (Or.inr h)
      rcases hz with hz | hz
      · exact False.elim (hb hz)
      · exact Or.inr (by simpa only [decodedPair_eq_actual hR hm z hx hy] using hz)
  exact (event_mono P _ _ hsub).trans
    ((event_union P bad
      (fun z => ε ≤ |max 0 (min 1 (actualAverage z)) - ρ^2|)).trans
      (add_le_add (pair_boundary_mass_bound L R h hm ρ (by linarith) hρ1)
        (actual_clipped_tail_bound ρ hρ0 hρ1 L R hL hRpos ε hε)))

end DivergingKmers
