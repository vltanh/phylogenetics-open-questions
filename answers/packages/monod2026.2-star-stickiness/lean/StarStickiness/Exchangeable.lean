module

public import StarStickiness.Boundary
public import StarStickiness.Modulus
public import StarStickiness.Stickiness

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

open MeasureTheory ProbabilityTheory

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem Proofs.exchangeable_partition (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ))
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y) (hr : Integrable Radius law)
    (w : Finset (LeafPair X)) (hp : PartitionSet w) (he : w.Nonempty) (hf : w ≠ univ) :
    (∫ y, Radius y ∂law) / (Fintype.card X : ℝ) ≤ expectedSlope law w := by
  have := inhabited_pairs hn
  let N : ℝ := Fintype.card (Equiv.Perm X)
  let n : ℝ := Fintype.card X
  have hn' : 0 < n := by
    unfold n
    exact_mod_cast (show 0 < Fintype.card X by omega)
  obtain ⟨hi',heq⟩ := orbit_integral law hperm _ (integral_cut law hr w)
  have hb : (fun y => N * Radius y / n) ≤ᵐ[law]
      (fun y => ∑ p : Equiv.Perm X, cutValue w (relabel p y)) := by
    filter_upwards [hu] with y hy
    apply (div_le_iff₀ hn').mpr
    simp only [cutValue,radius_relabel,← mul_sum]
    unfold N n
    linarith [mul_le_mul_of_nonneg_right (partition_orbit w hp he hf hy) (radius_nn y)]
  have h := integral_mono_ae ((hr.const_mul N).div_const n) hi' hb
  rw [integral_div,integral_const_mul,heq,mul_div_assoc] at h
  exact le_of_mul_le_mul_left h (show 0 < N by unfold N; positivity)

theorem Proofs.exchangeable_rooted_margin (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) {u : LeafPair X → ℝ} (hU : Ultra u) :
    PopulationLoss law 0 + 2 * ((∫ y, Radius y ∂law) / (Fintype.card X : ℝ)) * Radius u ≤
      PopulationLoss law u := by
  have := inhabited_pairs hn
  have hh := law_rooted_bound hn law hu h2 0 ((∫ y, Radius y ∂law) / (Fintype.card X : ℝ))
  have hm : (law.map fun y => y - 0) = law := by simp
  rw [hm] at hh
  simp only [sub_zero] at hh
  exact hh (fun w ha he hf => Proofs.exchangeable_partition hn law hperm hu
    (integral_radius law h2) w ((Proofs.active_zero _).mp ha) he hf) hU

theorem Proofs.ae_rooted_empirical {Ω : Type*} [MeasurableSpace Ω]
    (hn : 3 ≤ Fintype.card X)
    (μ : Measure Ω) (law : Measure (LeafPair X → ℝ))
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y) (hr : Integrable Radius law)
    (data : ℕ → Ω → LeafPair X → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hi' : Pairwise fun i j => IndepFun (data i) (data j) μ)
    (d : ℝ) (hd : d < (∫ y, Radius y ∂law) / (Fintype.card X : ℝ)) :
    ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop, ∀ u, Ultra u →
      SampleLoss (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
        (fun i : Fin m => data i.val ω) 0 + 2 * d * Radius u ≤
      SampleLoss (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
        (fun i : Fin m => data i.val ω) u := by
  have := inhabited_pairs hn
  filter_upwards [ae_empirical_slopes μ law hr data hm hi'] with ω hω
  have hall : ∀ᶠ m : ℕ in atTop, ∀ w, PartitionSet w → w.Nonempty → w ≠ univ →
      d ≤ SampleSlope (fun _ : Fin m => (1 : ℝ) / (m : ℝ)) (fun i : Fin m => data i.val ω) w := by
    simp only [Filter.eventually_all]
    intro w hp he hf
    have hh := hd.trans_le (Proofs.exchangeable_partition hn law hperm hu hr w hp he hf)
    exact (Filter.Tendsto.eventually_const_lt hh (hω w)).mono fun _ h => h.le
  filter_upwards [hall] with m h
  exact rooted_margin hn _ _ (fun _ => by positivity) d h

end StarStickinessDraft
