import ClockSearch.Pruning

noncomputable section
open Finset

namespace ClockSearch

theorem unit_product {M : Type*} (s : Finset M) {z : M → ℝ} (hz : Cube z) :
    0 ≤ ∏ i ∈ s, z i ∧ (∏ i ∈ s, z i) ≤ 1 := by
  exact ⟨prod_nonneg (fun i _ => (hz i).1),
    prod_le_one₀ (fun i _ => (hz i).1) (fun i _ => (hz i).2)⟩

theorem product_lipschitz {M : Type*} (s : Finset M) {z w : M → ℝ}
    (hz : Cube z) (hw : Cube w) {δ : ℝ} (hδ : 0 ≤ δ)
    (hzw : ∀ i, |z i-w i| ≤ δ) :
    |(∏ i ∈ s, z i)-(∏ i ∈ s, w i)| ≤ s.card*δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi]
      have h := (product_abs (unit_product s hz) (hw i)).trans (add_le_add (hzw i) ih)
      simpa [Nat.cast_add, Nat.cast_one, add_mul, add_comm, add_left_comm] using h

theorem rank_lift_cube {E M : Type*} (ranks : E → Finset M)
    {z : M → ℝ} (hz : Cube z) : Cube (rankLift ranks z) := by
  intro e
  exact unit_product (ranks e) hz

theorem interior_edge_fidelity {E M : Type*} (ranks : E → Finset M)
    {z : M → ℝ} (hz : Interior z) (e : E) (he : (ranks e).Nonempty) :
    0 < rankLift ranks z e ∧ rankLift ranks z e < 1 := by
  constructor
  · exact prod_pos (fun i _ => (hz i).1)
  · have h := prod_lt_prod_of_nonempty₀ (s := ranks e)
      (fun i _ => (hz i).1) (fun i _ => (hz i).2) he
    simpa [rankLift] using h

theorem ranked_likelihood_bounds {S E A M : Type*}
    [Fintype S] [DecidableEq S] {N : ℕ}
    (π : Stationary S) (t : Tree E A) (ranks : E → Finset M)
    (data : Fin N → A → S) {z : M → ℝ} (hz : Cube z) :
    0 ≤ rankedLikelihood π t ranks data z ∧ rankedLikelihood π t ranks data z ≤ 1 := by
  apply unit_product (univ : Finset (Fin N))
  intro j
  have hs := site_bounds π (u := 1) (by norm_num) (rank_lift_cube ranks hz) (data j) t
  exact ⟨(pow_nonneg (by simp [floorProb]) _).trans hs.1,hs.2⟩

theorem ranked_likelihood_lipschitz {S E A M : Type*}
    [Fintype S] [DecidableEq S] [Fintype M] {N : ℕ}
    (π : Stationary S) (t : Tree E A) (ranks : E → Finset M)
    (data : Fin N → A → S) :
    CubeLipschitz (rankedLikelihood π t ranks data)
      ((N:ℝ)*t.edges*Fintype.card M) := by
  intro z w hz hw δ hδ hzw
  have hlift : ∀ e, |rankLift ranks z e-rankLift ranks w e| ≤
      (Fintype.card M:ℝ)*δ := by
    intro e
    have hcard : ((ranks e).card:ℝ) ≤ Fintype.card M := by
      exact_mod_cast card_le_univ (ranks e)
    exact (product_lipschitz (ranks e) hz hw hδ hzw).trans
      (mul_le_mul_of_nonneg_right hcard hδ)
  have hsite (j : Fin N) :
      |siteProb π 1 t (rankLift ranks z) (data j)-
       siteProb π 1 t (rankLift ranks w) (data j)| ≤
      (t.edges:ℝ)*((Fintype.card M:ℝ)*δ) :=
    site_lipschitz π (by norm_num) (rank_lift_cube ranks hz)
      (rank_lift_cube ranks hw) (by positivity) hlift (data j) t
  have unit (v : M → ℝ) (hv : Cube v) (j : Fin N) :
      0 ≤ siteProb π 1 t (rankLift ranks v) (data j) ∧
      siteProb π 1 t (rankLift ranks v) (data j) ≤ 1 := by
    have hs := site_bounds π (u := 1) (by norm_num) (rank_lift_cube ranks hv) (data j) t
    exact ⟨(pow_nonneg (by simp [floorProb]) _).trans hs.1,hs.2⟩
  have h := product_lipschitz (univ : Finset (Fin N)) (unit z hz) (unit w hw)
    (by positivity : 0 ≤ (t.edges:ℝ)*((Fintype.card M:ℝ)*δ)) hsite
  simpa [rankedLikelihood, mul_assoc] using h

theorem height_difference {m a b : ℕ} (δ : Fin m → ℝ) (hab : a ≤ b) :
    height δ b-height δ a = ∑ i ∈ crossingRanks m a b, δ i := by
  unfold height crossingRanks
  rw [← sum_sub_distrib, sum_filter]
  apply sum_congr rfl
  intro i hi
  split_ifs <;> simp_all <;> omega

theorem positive_increments_strict_heights {m a b : ℕ} (δ : Fin m → ℝ)
    (hδ : ∀ i, 0 < δ i) (hab : a < b) (hb : b ≤ m) : height δ a < height δ b := by
  have hsum : 0 < ∑ i ∈ crossingRanks m a b, δ i := by
    apply sum_pos'
    · intro i hi
      exact (hδ i).le
    · refine ⟨⟨a,lt_of_lt_of_le hab hb⟩,?_,hδ _⟩
      simp [crossingRanks,hab]
  rw [← height_difference δ hab.le] at hsum
  linarith

theorem exponential_rank_product {E M : Type*} (ranks : E → Finset M)
    (δ : M → ℝ) (e : E) :
    rankLift ranks (fun i => Real.exp (-δ i)) e =
      Real.exp (-(∑ i ∈ ranks e, δ i)) := by
  simp only [rankLift, ← Real.exp_sum, sum_neg_distrib]

theorem nonnegative_increments_cube {M : Type*} (δ : M → ℝ) (hδ : ∀ i, 0 ≤ δ i) :
    Cube (fun i => Real.exp (-δ i)) := by
  intro i
  constructor
  · exact (Real.exp_pos _).le
  · apply Real.exp_le_one_iff.mpr
    linarith [hδ i]

theorem interior_clock_realization {E M : Type*} (ranks : E → Finset M)
    {z : M → ℝ} (hz : Interior z) :
    ∃ δ : M → ℝ, (∀ i, 0 < δ i) ∧
      ∀ e, Real.exp (-(∑ i ∈ ranks e, δ i)) = rankLift ranks z e := by
  refine ⟨fun i => -Real.log (z i),?_,?_⟩
  · intro i
    exact neg_pos.mpr (Real.log_neg (hz i).1 (hz i).2)
  · intro e
    rw [← exponential_rank_product]
    apply prod_congr rfl
    intro i hi
    simp [Real.exp_log (hz i).1]

theorem interiorize_bounds {M : Type*} {z : M → ℝ} (hz : Cube z)
    {δ : ℝ} (hδ : 0 < δ) (hsmall : δ < 1/2) :
    Interior (interiorize δ z) ∧ ∀ i, |interiorize δ z i-z i| ≤ δ := by
  constructor
  · intro i
    dsimp [interiorize]
    constructor <;> nlinarith [(hz i).1,(hz i).2]
  · intro i
    apply abs_le.mpr
    dsimp [interiorize]
    constructor <;> nlinarith [(hz i).1,(hz i).2]

theorem interiorize_likelihood {S E A M : Type*}
    [Fintype S] [DecidableEq S] [Fintype M] {N : ℕ}
    (π : Stationary S) (t : Tree E A) (ranks : E → Finset M)
    (data : Fin N → A → S) {z : M → ℝ} (hz : Cube z)
    {δ : ℝ} (hδ : 0 < δ) (hsmall : δ < 1/2) :
    Interior (interiorize δ z) ∧
    |rankedLikelihood π t ranks data (interiorize δ z)-rankedLikelihood π t ranks data z|
      ≤ ((N:ℝ)*t.edges*Fintype.card M)*δ := by
  have h := interiorize_bounds hz hδ hsmall
  exact ⟨h.1,ranked_likelihood_lipschitz π t ranks data _ _
    (fun i => ⟨(h.1 i).1.le,(h.1 i).2.le⟩) hz δ hδ.le h.2⟩

lemma average_positive {S : Type*} [Fintype S] [Nonempty S]
    (π : Stationary S) {f : S → ℝ} (hf : ∀ s, 0 < f s) : 0 < average π f := by
  apply sum_pos
  · intro s hs
    exact mul_pos (π.lower_pos.trans_le (π.lower_le s)) (hf s)
  · exact univ_nonempty

lemma refresh_positive {S : Type*} [Fintype S] [Nonempty S]
    (π : Stationary S) {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 1)
    {f : S → ℝ} (hf : ∀ s, 0 < f s) (s : S) : 0 < refresh π z f s := by
  have hav := average_positive π hf
  by_cases hzero : z=0
  · simpa [refresh,hzero] using hav
  · have hpos : 0 < z := lt_of_le_of_ne hz.1 (Ne.symm hzero)
    exact add_pos_of_pos_of_nonneg (mul_pos hpos (hf s))
      (mul_nonneg (sub_nonneg.mpr hz.2) hav.le)

theorem prune_positive {S E A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (π : Stationary S) {z : E → ℝ} (hz : Cube z) (y : A → S)
    (t : Tree E A) (hpend : PendantInterior z t) (s : S) : 0 < prune π 1 z y t s := by
  have aux (a : Tree E A) : PendantInterior z a → ∀ v, 0 < prune π 1 z y a v := by
    induction a with
    | leaf e a =>
        intro hp v
        have hav : average π (fun w => if w=y a then (1:ℝ) else 0) = π.prob (y a) := by
          simp [average]
        have hl : 0 < (1-z e)*π.prob (y a) :=
          mul_pos (sub_pos.mpr hp) (π.lower_pos.trans_le (π.lower_le _))
        simp only [prune,one_mul,refresh,hav]
        split_ifs <;> nlinarith [(hz e).1]
    | fork e l r ihl ihr =>
        intro hp v
        exact refresh_positive π (hz e)
          (fun w => mul_pos (ihl hp.1 w) (ihr hp.2 w)) v
  exact aux t hpend s

theorem ranked_likelihood_positive {S E A M : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] {N : ℕ}
    (π : Stationary S) (t : Tree E A) (ranks : E → Finset M)
    (hspans : PendantSpans ranks t) (data : Fin N → A → S)
    {z : M → ℝ} (hz : Interior z) : 0 < rankedLikelihood π t ranks data z := by
  have all (a : Tree E A) : PendantSpans ranks a → PendantInterior (rankLift ranks z) a := by
    induction a with
    | leaf e a => exact fun hs => (interior_edge_fidelity ranks hz e hs).2
    | fork e l r ihl ihr => exact fun hs => ⟨ihl hs.1,ihr hs.2⟩
  have hp := all t hspans
  apply prod_pos
  intro j hj
  exact average_positive π (prune_positive π
    (rank_lift_cube ranks (fun i => ⟨(hz i).1.le,(hz i).2.le⟩)) (data j) t hp)

end ClockSearch
