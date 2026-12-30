module

public import CalibratedGap.Orbit

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace CalibratedGap

variable {Ω : Type} [Fintype Ω]

lemma lawUniform (hn : 0 < Fintype.card Ω) : Law (uniform Ω) := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor
  · intro i
    unfold uniform
    positivity
  · simp [uniform, h]

lemma uniformScale (f : Ω → ℝ) :
    (∑ v, uniform Ω v * f v) = (∑ v, f v) / Fintype.card Ω := by
  simp only [uniform, ← sum_mul, div_eq_mul_inv, mul_comm]

/-- `thm:level` Every pointwise upper bound on its own inclusive null tail is a valid p-value. -/
theorem composite_null_level {Ω : Type} [Fintype Ω] (μ T bound : Ω → ℝ)
    (hμ : ∀ w, 0 ≤ μ w) (hnorm : ∑ w, μ w = 1)
    (hbound : ∀ w, tail μ T (T w) ≤ bound w)
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∑ w, if bound w ≤ α then μ w else 0) ≤ α := by
  classical
  have _ := hnorm
  let E := univ.filter fun w => bound w ≤ α
  rw [← sum_filter]
  by_cases h : E.Nonempty
  · obtain ⟨v,hv,he⟩ := exists_min_image E T h
    have hαv : bound v ≤ α := (mem_filter.mp hv).2
    refine le_trans ?_ ((hbound v).trans hαv)
    unfold tail
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg
      (fun w hw => mem_filter.mpr ⟨mem_univ _,he _ hw⟩) (fun _ _ _ => hμ _)
  · change ∑ w ∈ E, μ w ≤ α
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    exact hα.1

variable {L : ℕ}

lemma refPos (b : Fin L → Row) : 0 < Fintype.card (Ref b) :=
  Fintype.card_pos_iff.mpr ⟨fun i => ⟨b i,ownOrbit (b i)⟩⟩

lemma jointUniform (b : Fin L → Row) (v : Ref b) :
    joint (β := fun i => ↥(orbit (b i))) (fun i => uniform ↥(orbit (b i))) v = uniform (Ref b) v := by
  unfold uniform joint Ref
  rw [Fintype.card_pi, Nat.cast_prod, prod_inv_distrib]

lemma nullJoint (b : Fin L → Row) (x : Fin L → ℝ) (f : Fin L → ℕ → ℝ) (v : Ref b) :
    joint (β := fun i => ↥(orbit (b i))) (fun i => rowTilt (b i) (x i) (f i)) v =
      nullLaw x f v := rfl

/-- `thm:tilt` Every monotone whole-bank statistic is dominated by the uniform orbit reference. -/
theorem tiltComparison (b : Fin L → Row)
    (x : Fin L → ℝ) (f : Fin L → ℕ → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ i, ConditionalBankLaw (b i) (f i)) (A : Ref b → ℝ)
    (hA : ∀ y z, (∀ i, towardNull (refBanks y i) (refBanks z i)) → A z ≤ A y) :
    Law (nullLaw (b := b) x f) ∧
    (∑ w : Ref b, nullLaw x f w * A w) ≤ ∑ w : Ref b, uniform (Ref b) w * A w := by
  let p (i) := rowTilt (b i) (x i) (f i)
  let q (i) := uniform ↥(orbit (b i))
  have hp (i) : Law (p i) := tiltLaw _ _ _ (hx i) (hf i)
  have hq (i) : Law (q i) := lawUniform (orbitPos _)
  refine ⟨jointLaw p hp,?_⟩
  simp only [← jointUniform b, ← nullJoint b]
  apply compareProduct p q A (fun i => (hp i).1) (fun i => (hq i).1)
  intro i y
  apply oneTilt _ _ _ (hx i) (hf i) (fun v => A (join i v y))
  intro v w h
  apply hA
  intro j
  unfold refBanks
  by_cases he : j = i
  · subst j
    rw [joinSelf,joinSelf]
    exact h
  · rw [joinOther _ _ _ j he,joinOther _ _ _ j he]
    exact ⟨rfl,le_rfl,le_rfl⟩

lemma indicatorLe {a b : Prop} [Decidable a] [Decidable b] (h : a → b) :
    (if a then (1:ℝ) else 0) ≤ if b then 1 else 0 := by
  by_cases ha : a
  · simp [ha, h ha]
  · split_ifs <;> norm_num

lemma dominatingEvent (b : Fin L → Row)
    (x : Fin L → ℝ) (f : Fin L → ℕ → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ i, ConditionalBankLaw (b i) (f i)) (e : Ref b → Prop) [DecidablePred e]
    (he : ∀ y z, (∀ i, towardNull (refBanks y i) (refBanks z i)) → e z → e y) :
    (∑ w : Ref b, if e w then nullLaw x f w else 0) ≤
      ∑ w : Ref b, if e w then uniform (Ref b) w else 0 := by
  simpa only [mul_ite, mul_one, mul_zero] using
    (tiltComparison b x f hx hf (fun w => if e w then 1 else 0)
      (fun y z h => indicatorLe (he y z h))).2

/-- `thm:tilt` The whole-bank upper tail is bounded by the inclusive uniform permutation tail. -/
theorem orbit_tilt_tail {L : ℕ} (b : Fin L → Row) (x : Fin L → ℝ)
    (f : Fin L → ℕ → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ i, ConditionalBankLaw (b i) (f i))
    (T : (Fin L → Row) → ℝ) (hT : MonotoneEvidence T) (a : ℝ) :
    (∑ w : Ref b, if a ≤ T (refBanks w) then nullLaw x f w else 0) ≤
      (∑ w : Ref b, if a ≤ T (refBanks w) then 1 else 0) /
        (Fintype.card (Ref b) : ℝ) := by
  refine (dominatingEvent b x f hx hf (fun w => a ≤ T (refBanks w))
    (fun y z h he => he.trans (hT _ _ h))).trans_eq ?_
  rw [← uniformScale]
  simp only [mul_ite, mul_one, mul_zero]

/-- `thm:perm` The exact conditional permutation test controls the null size. -/
theorem exact_permutation_level {L : ℕ} (b : Fin L → Row) (x : Fin L → ℝ)
    (f : Fin L → ℕ → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ i, ConditionalBankLaw (b i) (f i))
    (T : (Fin L → Row) → ℝ) (hT : MonotoneEvidence T)
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∑ w : Ref b, if referenceP T w ≤ α then nullLaw x f w else 0) ≤ α := by
  have h0 := (tiltComparison b x f hx hf (fun _ => 0) (by simp)).1
  apply composite_null_level (nullLaw (b := b) x f) (fun w => T (refBanks w))
    (referenceP T) h0.1 h0.2 _ α hα
  intro w
  exact orbit_tilt_tail b x f hx hf T hT _

/-- `thm:level` Prespecified tests can share a level budget without independence. -/
theorem allocatedLevel {I : Type} [Fintype I] (μ : Ω → ℝ) (hμ : Law μ)
    (p : I → Ω → ℝ) (a : I → ℝ) (α : ℝ) (ha : ∑ i, a i ≤ α)
    (h : ∀ i, (∑ w, if p i w ≤ a i then μ w else 0) ≤ a i) :
    eventMass μ (fun w => ∃ i, p i w ≤ a i) ≤ α := by
  apply le_trans _ ((sum_le_sum (fun i _ => h i)).trans ha)
  rw [sum_comm]
  unfold eventMass
  apply sum_le_sum
  intro w _
  have he (i) (_hi : i ∈ univ) : 0 ≤ if p i w ≤ a i then μ w else 0 := by
    split <;> first | exact le_rfl | exact hμ.1 _
  split
  next hw =>
    obtain ⟨i,hi⟩ := hw
    have hh := single_le_sum he (mem_univ i)
    rwa [ite_eq_left hi] at hh
  next => exact sum_nonneg he

end CalibratedGap
