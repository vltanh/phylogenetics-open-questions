import Mathlib

/-! Exact passage from labelled objects to uniform isomorphism classes.
The orbit-size relation is proved from the actual finite group action.
No equidistribution or orbit-count identity is assumed.  This source is a
manually reviewed draft, not a compiled or kernel-checked development. -/

open scoped BigOperators

namespace TwoCard

-- BEGIN ORBIT SHARED DEFINITIONS
abbrev OrbitSpace (G X : Type*) [Group G] [MulAction G X] :=
  Quotient (MulAction.orbitRel G X)

def classOf (G : Type*) {X : Type*} [Group G] [MulAction G X]
    (x : X) : OrbitSpace G X := Quotient.mk _ x

noncomputable def stabilizerSize (G : Type*) {X : Type*}
    [Group G] [MulAction G X] (x : X) : ℕ :=
  Nat.card (MulAction.stabilizer G x)

noncomputable def labelledBadProbability (G X : Type*)
    [Group G] [MulAction G X] [Fintype X]
    (bad : OrbitSpace G X → Prop) : ℝ := by
  classical
  exact (∑ x : X, if bad (classOf G x) then (1 : ℝ) else 0) /
    (Fintype.card X : ℝ)

noncomputable def orbitBadProbability (G X : Type*)
    [Group G] [MulAction G X] [Fintype (OrbitSpace G X)]
    (bad : OrbitSpace G X → Prop) : ℝ := by
  classical
  exact (∑ q : OrbitSpace G X, if bad q then (1 : ℝ) else 0) /
    (Fintype.card (OrbitSpace G X) : ℝ)

noncomputable def meanStabilizerExcess (G X : Type*)
    [Group G] [MulAction G X] [Fintype X] : ℝ :=
  (∑ x : X, ((stabilizerSize G x : ℝ)-1)) / (Fintype.card X : ℝ)
-- END ORBIT SHARED DEFINITIONS

section FiniteAction

variable (G X : Type*) [Group G] [MulAction G X]
  [Fintype G] [Fintype X] [Fintype (OrbitSpace G X)]

private lemma stabilizerSize_eq {x y : X}
    (h : classOf G x=classOf G y) :
    stabilizerSize G x=stabilizerSize G y := by
  exact Nat.card_congr
    (MulAction.stabilizerEquivStabilizerOfOrbitRel (Quotient.exact h)).toEquiv

/-- The fibre of the orbit projection is the actual orbit, not an
abstract collection with a supplied cardinality. -/
private lemma fibre_stabilizer_card [DecidableEq (OrbitSpace G X)] (x : X) :
    Fintype.card {y : X // classOf G y=classOf G x} * stabilizerSize G x =
      Fintype.card G := by
  classical
  let e : {y : X // classOf G y=classOf G x} ≃ MulAction.orbit G x :=
    { toFun := fun y => ⟨y.1,Quotient.exact y.2⟩
      invFun := fun y => ⟨y.1,Quotient.sound y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
  rw [← Fintype.card_congr e] at h
  simpa [stabilizerSize,Nat.card_eq_fintype_card] using h

/-- The exact weighted counting identity underlying the uniform quotient
law.  Its proof groups labelled objects by fibres and uses orbit-stabilizer. -/
theorem stabilizer_weighted_sum (f : OrbitSpace G X → ℝ) :
    (∑ x : X, (stabilizerSize G x : ℝ)*f (classOf G x)) =
      (Fintype.card G : ℝ)*∑ q : OrbitSpace G X, f q := by
  classical
  calc
    (∑ x : X, (stabilizerSize G x : ℝ)*f (classOf G x)) =
        ∑ q : OrbitSpace G X,
          ∑ x : {x : X // classOf G x=q},
            (stabilizerSize G x.1 : ℝ)*f (classOf G x.1) :=
      (Fintype.sum_fiberwise (classOf G)
        (fun x : X => (stabilizerSize G x : ℝ)*f (classOf G x))).symm
    _ = ∑ q : OrbitSpace G X, (Fintype.card G : ℝ)*f q := by
      apply Finset.sum_congr rfl
      intro q _
      refine Quotient.inductionOn q ?_
      intro x
      have hc : (Fintype.card {y : X // classOf G y=classOf G x} : ℝ)*
          (stabilizerSize G x : ℝ)=(Fintype.card G : ℝ) := by
        exact_mod_cast fibre_stabilizer_card G X x
      calc
        (∑ y : {y : X // classOf G y=classOf G x},
            (stabilizerSize G y.1 : ℝ)*f (classOf G y.1)) =
            ∑ _y : {y : X // classOf G y=classOf G x},
              (stabilizerSize G x : ℝ)*f (classOf G x) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [stabilizerSize_eq G X y.2,y.2]
        _ = ((Fintype.card {y : X // classOf G y=classOf G x} : ℝ)*
            (stabilizerSize G x : ℝ))*f (classOf G x) := by
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
          ring
        _ = (Fintype.card G : ℝ)*f (classOf G x) := by rw [hc]
    _ = (Fintype.card G : ℝ)*∑ q : OrbitSpace G X, f q := by
      rw [Finset.mul_sum]

theorem stabilizerSize_one_le (x : X) : 1 ≤ (stabilizerSize G x : ℝ) := by
  classical
  have hp : 0 < Fintype.card (MulAction.stabilizer G x) :=
    Fintype.card_pos_iff.mpr inferInstance
  have h1 : 1 ≤ Fintype.card (MulAction.stabilizer G x) := hp
  simpa [stabilizerSize,Nat.card_eq_fintype_card] using
    (show (1 : ℝ) ≤ (Fintype.card (MulAction.stabilizer G x) : ℝ) by
      exact_mod_cast h1)

variable [Nonempty X]

/-- Uniform orbit probability is the stabilizer-weighted labelled law. -/
theorem orbit_bad_probability_identity (bad : OrbitSpace G X → Prop) :
    orbitBadProbability G X bad =
      (∑ x : X, if bad (classOf G x) then (stabilizerSize G x : ℝ) else 0) /
        (∑ x : X, (stabilizerSize G x : ℝ)) := by
  classical
  have hnum := stabilizer_weighted_sum G X
    (fun q => if bad q then (1 : ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero] at hnum
  have hden : (∑ x : X, (stabilizerSize G x : ℝ))=
      (Fintype.card G : ℝ)*(Fintype.card (OrbitSpace G X) : ℝ) := by
    simpa using stabilizer_weighted_sum G X (fun _ => (1 : ℝ))
  have hG : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α:=G))
  letI : Nonempty (OrbitSpace G X) := ⟨classOf G (Classical.choice inferInstance)⟩
  have hQ : (Fintype.card (OrbitSpace G X) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α:=OrbitSpace G X))
  unfold orbitBadProbability
  rw [hnum,hden]
  field_simp [hG,hQ]

/-- The excess automorphism expectation controls the change of measure.
Asymmetry with high probability alone is not used as a substitute. -/
theorem orbit_bad_probability_le (bad : OrbitSpace G X → Prop) :
    orbitBadProbability G X bad ≤ labelledBadProbability G X bad +
      meanStabilizerExcess G X := by
  classical
  let A := ∑ x : X, if bad (classOf G x) then (stabilizerSize G x : ℝ) else 0
  let b := ∑ x : X, if bad (classOf G x) then (1 : ℝ) else 0
  let s := ∑ x : X, (stabilizerSize G x : ℝ)
  let e := ∑ x : X, ((stabilizerSize G x : ℝ)-1)
  let n := (Fintype.card X : ℝ)
  have hn : 0<n := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty X))
  have hns : n≤s := by
    have h := Finset.sum_le_sum
      (fun (x : X) (_ : x ∈ Finset.univ) => stabilizerSize_one_le G X x)
    simpa [n,s] using h
  have hA : 0≤A := by
    apply Finset.sum_nonneg
    intro x _
    split_ifs <;> positivity
  have hAb : A≤b+e := by
    dsimp [A,b,e]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    have hx := stabilizerSize_one_le G X x
    split_ifs <;> linarith
  calc
    orbitBadProbability G X bad = A/s := orbit_bad_probability_identity G X bad
    _ ≤ A/n := div_le_div_of_nonneg_left hA hn hns
    _ ≤ (b+e)/n := div_le_div_of_nonneg_right hAb hn.le
    _ = labelledBadProbability G X bad+meanStabilizerExcess G X := by
      unfold labelledBadProbability meanStabilizerExcess
      dsimp [b,e,n]
      ring

theorem orbit_bad_probability_nonneg (bad : OrbitSpace G X → Prop) :
    0≤orbitBadProbability G X bad := by
  classical
  unfold orbitBadProbability
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro q _
    split_ifs <;> norm_num
  · positivity

end FiniteAction

/-- Limit transfer for a sequence of actual finite actions, including
internal-vertex permutations acting on labelled networks. -/
theorem orbit_probability_tendsto_zero
    (G X : ℕ → Type*)
    [∀ n, Group (G n)] [∀ n, MulAction (G n) (X n)]
    [∀ n, Fintype (G n)] [∀ n, Fintype (X n)]
    [∀ n, Nonempty (X n)]
    [∀ n, Fintype (OrbitSpace (G n) (X n))]
    (bad : ∀ n, OrbitSpace (G n) (X n) → Prop)
    (hl : Filter.Tendsto
      (fun n => labelledBadProbability (G n) (X n) (bad n))
      Filter.atTop (nhds 0))
    (ha : Filter.Tendsto
      (fun n => meanStabilizerExcess (G n) (X n))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n => orbitBadProbability (G n) (X n) (bad n))
      Filter.atTop (nhds 0) := by
  apply squeeze_zero
  · intro n
    exact orbit_bad_probability_nonneg (G n) (X n) (bad n)
  · intro n
    exact orbit_bad_probability_le (G n) (X n) (bad n)
  · simpa using hl.add ha

end TwoCard
