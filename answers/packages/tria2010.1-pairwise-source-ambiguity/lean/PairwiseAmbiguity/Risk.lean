module

public import PairwiseAmbiguity.Mass
public import PairwiseAmbiguity.Grid

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace PairwiseAmbiguity
open Finset
open scoped Classical

variable {I J : Type} [Fintype I]

private theorem hist_subset {T : Type} [Fintype T] (f : I → J → ℕ) (p : I → ℝ)
    (hp : law p) (m : ℕ) (H : T → I → ℕ) (hinj : Function.Injective H)
    (t : (J → ℕ) → ℝ) (ht : ∀ z, 0 ≤ t z) :
    ∑ k, fiberMass p m (H k) * t (featureCount f (H k)) ≤
      ∑ x : Fin m → I, productMass p x * t (observable f x) := by
  unfold fiberMass
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : ∃ k, histogram x = H k
  · obtain ⟨k,hk⟩ := hx
    rw [sum_eq_single k]
    · rw [ite_eq_left hk,← hk,read_histogram]
    · intro l _ hl
      rw [ite_eq_right (show histogram x ≠ H l from fun e => hl (hinj (e.symm.trans hk))),
        zero_mul]
    · simp
  · push Not at hx
    simp only [hx,↓reduceIte,zero_mul,sum_const_zero]
    exact mul_nonneg (prod_nonneg fun i _ => (hp.1 (x i)).le) (ht _)

private theorem test_lower {a b u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (ha : v ≤ a) (hb : v ≤ b) :
    v ≤ a*u + b*(1-u) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) hu.1,
    mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hu.2)]

private def constant (p : I → ℝ) (K : ℝ) : ℝ :=
  Real.exp (Real.log (2 * Real.pi) / 2 - ∑ i, (1 + K^2 / p i))

private theorem grid_lower (f : I → J → ℕ) (p q : I → ℝ) (hp : law p) (hq : law q)
    (m : ℕ) (hm : 0 < m) (K : ℝ) (a : I) (H G : Grid a m → I → ℕ)
    (hH : Function.Injective H) (hG : Function.Injective G)
    (h : ∀ k, central p K m (H k) ∧ central q K m (G k) ∧
        featureCount f (H k) = featureCount f (G k))
    (t : (J → ℕ) → ℝ) (ht : ∀ z, 0 ≤ t z ∧ t z ≤ 1) :
    min (constant p K) (constant q K) ≤ risk f p q m t := by
  let c := min (constant p K) (constant q K)
  let r := Real.sqrt m
  let d := Fintype.card I
  have hc : 0 < c := lt_min (Real.exp_pos _) (Real.exp_pos _)
  have hr : 0 < r := by unfold r; positivity
  unfold risk
  rw [sum_add_distrib]
  refine le_trans ?_ (add_le_add (hist_subset f p hp m H hH t (fun z => (ht z).1))
    (hist_subset f q hq m G hG (fun z => 1-t z) (fun z => sub_nonneg.mpr (ht z).2)))
  rw [← sum_add_distrib]
  apply le_of_mul_le_mul_right _ (pow_pos hr d)
  rw [sum_mul]
  calc
    c * r^d ≤ ∑ _k : Grid a m, c * r := by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (grid_size a m) hc.le
    _ ≤ _ := by
      refine sum_le_sum fun k _ => ?_
      obtain ⟨hc₁,hc₂,e⟩ := h k
      rw [e,add_mul,mul_right_comm (fiberMass p _ _),mul_right_comm (fiberMass q _ _)]
      exact test_lower (ht _)
        ((mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le).trans (central_mass p hp K m hm _ hc₁))
        ((mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le).trans (central_mass q hq K m hm _ hc₂))

private theorem short_lower (f : I → J → ℕ) (p q : I → ℝ) (hp : law p) (hq : law q)
    (m N : ℕ) (hm : m ≤ N) (a : I)
    (t : (J → ℕ) → ℝ) (ht : ∀ z, 0 ≤ t z ∧ t z ≤ 1) :
    min (p a ^ N) (q a ^ N) ≤ risk f p q m t := by
  let x : Fin m → I := fun _ => a
  have arm (u : I → ℝ) (hu : law u) : u a ^ N ≤ productMass u x := by
    have h₁ : u a ≤ 1 := (single_le_sum (f := u) (fun i _ => (hu.1 i).le)
      (mem_univ a)).trans_eq hu.2
    simpa [productMass,x] using pow_le_pow_of_le_one (hu.1 a).le h₁ hm
  unfold risk
  refine le_trans ?_ (single_le_sum ?_ (mem_univ x))
  · exact test_lower (ht _) ((min_le_left _ _).trans (arm p hp))
      ((min_le_right _ _).trans (arm q hq))
  · intro y _
    exact add_nonneg (mul_nonneg (prod_nonneg fun i _ => (hp.1 (y i)).le) (ht _).1)
      (mul_nonneg (prod_nonneg fun i _ => (hq.1 (y i)).le) (sub_nonneg.mpr (ht _).2))

/-- `thm:barrier` Equal feature means force uniformly positive risk for every sample size. -/
theorem common_mean_barrier [Fintype J] (f : I → J → ℕ) (p q : I → ℝ)
    (hp : law p) (hq : law q) (hmean : featureMean f p = featureMean f q) (a : I) :
    ∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, ∀ t : (J → ℕ) → ℝ,
      (∀ z, 0 ≤ t z ∧ t z ≤ 1) → η ≤ risk f p q m t := by
  obtain ⟨K,N,h⟩ := matched_histograms f p q hp hq hmean a
  refine ⟨min (min (constant p K) (constant q K)) (min (p a ^ N) (q a ^ N)),
    lt_min (lt_min (Real.exp_pos _) (Real.exp_pos _))
      (lt_min (pow_pos (hp.1 a) _) (pow_pos (hq.1 a) _)), fun m t ht => ?_⟩
  rcases le_or_gt m N with hm | hm
  · exact (min_le_right _ _).trans (short_lower f p q hp hq m N hm a t ht)
  obtain ⟨H,G,hH,hG,hh⟩ := h m hm.le
  exact (min_le_left _ _).trans (grid_lower f p q hp hq m (Nat.zero_le N |>.trans_lt hm)
    K a H G hH hG hh t ht)

/-- `cor:aggregate` The Hamming count matrix has a uniform testing obstruction. -/
theorem aggregate_lower {X Q : Type}
    [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q] (hq : 2 ≤ Fintype.card Q)
    (p q : Site X Q → ℝ) (hp : FullLaw p) (hlaw : FullLaw q)
    (hmean : ∀ i j, means p i j = means q i j) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ m : ℕ,
      ∀ test : (X → X → ℕ) → ℝ,
        (∀ z, 0 ≤ test z ∧ test z ≤ 1) → eta ≤ testingError (m := m) p q test := by
  let f (x : Site X Q) (j : X × X) : ℕ := if x j.1 = x j.2 then 0 else 1
  have he : featureMean f p = featureMean f q := by
    funext j
    simpa [featureMean,f, mul_ite,means] using hmean j.1 j.2
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Q by omega)
  obtain ⟨η,hη,h⟩ := common_mean_barrier f p q hp hlaw he (fun _ => a)
  refine ⟨η,hη,fun m test ht => ?_⟩
  exact h m (fun z => test (fun i j => z (i,j))) (fun _ => ht _)

/-- `cor:aggregate` The obstruction holds in particular for all sufficiently long samples. -/
theorem aggregate_error_bounded_away_from_zero {X Q : Type}
    [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q] (hq : 2 ≤ Fintype.card Q)
    (p q : Site X Q → ℝ) (hp : FullLaw p) (hlaw : FullLaw q)
    (hmean : ∀ i j, means p i j = means q i j) :
    ∃ eta : ℝ, 0 < eta ∧ ∃ N : ℕ, ∀ m ≥ N,
      ∀ test : (X → X → ℕ) → ℝ,
        (∀ z, 0 ≤ test z ∧ test z ≤ 1) → eta ≤ testingError (m := m) p q test := by
  obtain ⟨η,hη,h⟩ := aggregate_lower hq p q hp hlaw hmean
  exact ⟨η,hη,0,fun m _ => h m⟩

end PairwiseAmbiguity
