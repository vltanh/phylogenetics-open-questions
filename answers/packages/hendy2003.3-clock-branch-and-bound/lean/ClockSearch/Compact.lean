import ClockSearch.Cube

noncomputable section
open Finset

namespace ClockSearch

lemma continuous_sum_real {X I : Type*} [TopologicalSpace X]
    (s : Finset I) (f : I → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : X => (0:ℝ)))
  | @insert i s hi ih =>
      convert (hf i).add ih using 1
      ext x
      simp [sum_insert hi, Pi.add_apply]

lemma continuous_product_real {X I : Type*} [TopologicalSpace X]
    (s : Finset I) (f : I → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : X => (1:ℝ)))
  | @insert i s hi ih =>
      convert (hf i).mul ih using 1
      ext x
      simp [prod_insert hi, Pi.mul_apply]

lemma continuous_pruning {S E A : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) (y : A → S) (t : Tree E A) (s : S) :
    Continuous (fun z : E → ℝ => prune π 1 z y t s) := by
  induction t generalizing s with
  | leaf e a =>
      simp only [prune,refresh,average,one_mul]
      fun_prop
  | fork e l r ihl ihr =>
      have hc (v : S) := (ihl v).mul (ihr v)
      have hav := continuous_sum_real univ
        (fun v z => π.prob v*(prune π 1 z y l v*prune π 1 z y r v))
        (fun v => continuous_const.mul (hc v))
      exact ((continuous_apply e).mul (hc s)).add
        ((continuous_const.sub (continuous_apply e)).mul hav)

theorem ranked_likelihood_continuous {S E A M : Type*}
    [Fintype S] [DecidableEq S] {N : ℕ}
    (π : Stationary S) (t : Tree E A) (ranks : E → Finset M)
    (data : Fin N → A → S) : Continuous (rankedLikelihood π t ranks data) := by
  have hlift : Continuous (rankLift ranks) := by
    apply continuous_pi
    intro e
    exact continuous_product_real (ranks e) (fun i (z : M → ℝ) => z i) (fun i => continuous_apply i)
  have hsite (j : Fin N) : Continuous (fun z : E → ℝ => siteProb π 1 t z (data j)) :=
    continuous_sum_real univ (fun s z => π.prob s*prune π 1 z (data j) t s)
      (fun s => continuous_const.mul (continuous_pruning π (data j) t s))
  exact continuous_product_real univ
    (fun j z => siteProb π 1 t (rankLift ranks z) (data j)) (fun j => (hsite j).comp hlift)

theorem ranked_cube_maximum {S E A M : Type*}
    [Fintype S] [DecidableEq S] {N : ℕ}
    (π : Stationary S) (t : Tree E A) (ranks : E → Finset M)
    (data : Fin N → A → S) :
    ∃ z : M → ℝ, Cube z ∧
      ∀ w, Cube w → rankedLikelihood π t ranks data w ≤ rankedLikelihood π t ranks data z := by
  have hset : {z : M → ℝ | Cube z} = Set.Icc (fun _ => 0) (fun _ => 1) := by
    ext z
    constructor
    · intro h
      exact ⟨fun i => (h i).1,fun i => (h i).2⟩
    · rintro ⟨hl,hu⟩ i
      exact ⟨hl i,hu i⟩
  have hc : IsCompact {z : M → ℝ | Cube z} := by rw [hset]; exact isCompact_Icc
  exact hc.exists_isMaxOn ⟨fun _ => 0,fun _ => by norm_num⟩
    (ranked_likelihood_continuous π t ranks data).continuousOn

theorem finite_chart_maximum {S E A M T : Type*}
    [Fintype S] [DecidableEq S] [Fintype T] [Nonempty T] {N : ℕ}
    (π : Stationary S) (trees : T → Tree E A) (ranks : T → E → Finset M)
    (data : Fin N → A → S) :
    ∃ t : T, ∃ z : M → ℝ, Cube z ∧
      ∀ u w, Cube w → rankedLikelihood π (trees u) (ranks u) data w ≤
        rankedLikelihood π (trees t) (ranks t) data z := by
  classical
  choose z hz hmax using fun t => ranked_cube_maximum π (trees t) (ranks t) data
  obtain ⟨t,ht,hm⟩ := (univ : Finset T).exists_max_image
    (fun t => rankedLikelihood π (trees t) (ranks t) data (z t)) univ_nonempty
  exact ⟨t,z t,hz t,fun u w hw => (hmax u w hw).trans (hm u (mem_univ _))⟩

theorem interior_grid_bounds {M : Type*} (q : ℕ) (v : M → Fin (q+1)) :
    Interior (interiorGrid q v) := by
  intro i
  have hv : ((v i : ℕ):ℝ) ≤ q := by exact_mod_cast Nat.le_of_lt_succ (v i).isLt
  have hq : 0 ≤ (q:ℝ) := Nat.cast_nonneg q
  have hd : 0 < (q:ℝ)+2 := by linarith
  constructor
  · exact div_pos (by positivity) hd
  · apply (div_lt_one hd).mpr
    linarith

theorem interior_grid_cover {M : Type*} (q : ℕ) {z : M → ℝ} (hz : Cube z) :
    ∃ v : M → Fin (q+1), ∀ i, |z i-interiorGrid q v i| ≤ 2/((q:ℝ)+2) := by
  let v : M → Fin (q+1) := fun i =>
    ⟨⌊(q:ℝ)*z i⌋₊, Nat.lt_succ_iff.mpr
      (Nat.floor_le_of_le (show (q:ℝ)*z i ≤ (q:ℝ) by nlinarith [(hz i).2, (Nat.cast_nonneg q : (0:ℝ) ≤ q)]))⟩
  refine ⟨v,?_⟩
  intro i
  have hd : 0 < (q:ℝ)+2 := by positivity
  have hl := Nat.floor_le (mul_nonneg (Nat.cast_nonneg q) (hz i).1)
  have hu := Nat.lt_floor_add_one ((q:ℝ)*z i)
  have hnum : |((q:ℝ)+2)*z i-((v i : ℕ)+1:ℝ)| ≤ 2 := by
    apply abs_le.mpr
    dsimp [v]
    constructor <;> nlinarith [(hz i).1,(hz i).2]
  have hid : z i-interiorGrid q v i =
      (((q:ℝ)+2)*z i-((v i : ℕ)+1:ℝ))/((q:ℝ)+2) := by
    unfold interiorGrid
    field_simp
    <;> ring
  rw [hid,abs_div,abs_of_pos hd]
  exact div_le_div_of_nonneg_right hnum hd.le

theorem finite_grid_epsilon {T M : Type*} [Fintype T] [Nonempty T] [Fintype M]
    (f : T → (M → ℝ) → ℝ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hf : ∀ t, CubeLipschitz (f t) C) :
    ∃ q : ℕ, ∃ t : T, ∃ v : M → Fin (q+1), Interior (interiorGrid q v) ∧
      ∀ u z, Cube z → f u z ≤ f t (interiorGrid q v)+ε := by
  classical
  obtain ⟨q,hq⟩ := exists_nat_gt (2*C/ε)
  have hd : 0 < (q:ℝ)+2 := by positivity
  have hnum : 2*C ≤ ε*((q:ℝ)+2) := by
    have h := (div_lt_iff₀ hε).mp hq
    nlinarith
  have herr : C*(2/((q:ℝ)+2)) ≤ ε := by
    have h := (div_le_iff₀ hd).mpr hnum
    convert h using 1 <;> ring
  obtain ⟨best,hbest,hm⟩ := (univ : Finset (T × (M → Fin (q+1)))).exists_max_image
    (fun pair => f pair.1 (interiorGrid q pair.2)) univ_nonempty
  refine ⟨q,best.1,best.2,interior_grid_bounds q best.2,?_⟩
  intro u z hz
  obtain ⟨v,hv⟩ := interior_grid_cover q hz
  have hiv := interior_grid_bounds q v
  have hdiff := hf u z (interiorGrid q v) hz
    (fun i => ⟨(hiv i).1.le,(hiv i).2.le⟩) (2/((q:ℝ)+2)) (by positivity) hv
  have hle := (abs_le.mp hdiff).2
  have hmax := hm (u,v) (mem_univ _)
  dsimp at hmax
  linarith

theorem finite_clock_epsilon {S E A M T : Type*}
    [Fintype S] [DecidableEq S] [Fintype M] [Fintype T] [Nonempty T] {N D : ℕ}
    (π : Stationary S) (trees : T → Tree E A) (ranks : T → E → Finset M)
    (data : Fin N → A → S) (hD : ∀ t, (trees t).edges ≤ D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, ∃ t : T, ∃ v : M → Fin (q+1), Interior (interiorGrid q v) ∧
      ∀ u z, Cube z → rankedLikelihood π (trees u) (ranks u) data z ≤
        rankedLikelihood π (trees t) (ranks t) data (interiorGrid q v)+ε := by
  apply finite_grid_epsilon
    (fun t => rankedLikelihood π (trees t) (ranks t) data)
    (C := (N:ℝ)*D*Fintype.card M) (by positivity) hε
  intro t z w hz hw δ hδ hzw
  have h := ranked_likelihood_lipschitz π (trees t) (ranks t) data z w hz hw δ hδ hzw
  have hd : ((trees t).edges:ℝ) ≤ D := by exact_mod_cast hD t
  have hmul := mul_le_mul_of_nonneg_left hd (show 0 ≤ (N:ℝ) by positivity)
  have hmul2 := mul_le_mul_of_nonneg_right hmul (show 0 ≤ (Fintype.card M:ℝ) by positivity)
  exact h.trans (mul_le_mul_of_nonneg_right hmul2 hδ)

theorem finite_edge_upper_bounds {M : Type*} [Fintype M]
    (f : (M → ℝ) → ℝ) {C B : ℝ} (hC : 0 ≤ C) (hf : CubeLipschitz f C) :
    (∀ z, Cube z → f z ≤ B) ↔ (∀ z, Interior z → f z ≤ B) := by
  constructor
  · intro h z hz
    exact h z (fun i => ⟨(hz i).1.le,(hz i).2.le⟩)
  · intro h z hz
    by_contra hb
    have hgap : 0 < (f z-B)/2 := by linarith
    obtain ⟨q,t,v,hv,hall⟩ := finite_grid_epsilon
      (T := Unit) (fun _ => f) hC hgap (fun _ => hf)
    have hlow := h (interiorGrid q v) hv
    have hup := hall () z hz
    linarith

theorem finite_dyadic_depth {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ D : ℕ, C/(2:ℝ)^(D+1) ≤ ε := by
  obtain ⟨D,hD⟩ := exists_nat_gt (C/ε)
  have hp : (D:ℝ) < (2:ℝ)^(D+1) := by
    have hnat : D < 2^(D+1) := (Nat.lt_succ_self D).trans_le
      (Nat.le_of_lt (D+1).lt_two_pow_self)
    exact_mod_cast hnat
  refine ⟨D,(div_le_iff₀ (by positivity)).mpr ?_⟩
  have h := (div_lt_iff₀ hε).mp hD
  nlinarith

end ClockSearch
