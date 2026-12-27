import RandomRates.Coalescent

namespace RandomRates

open scoped BigOperators

variable {n : ℕ} (L : RateLaw n)

theorem edgePass_pos (t : ℝ) : 0 < edgePass L t :=
  mean_pos L (fun i => pass_pos (L.rate i) t)

theorem edgePass_le_one {t : ℝ} (ht : 0 ≤ t) : edgePass L t ≤ 1 :=
  mean_le_const L (fun i => pass_le_one (L.rate_nonneg i) ht)

theorem edgeSecond_ge (t : ℝ) : (edgePass L t) ^ 2 ≤ edgeSecond L t :=
  squared_mean_le_mean_square L _

theorem nextFactor_pos {c t F : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hF : 0 < F) : 0 < nextFactor L c t F :=
  mean_pos L (fun i => single_pos hc (L.rate_nonneg i) ht hF)

theorem nextFactor_le_one {c t F : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) : nextFactor L c t F ≤ 1 :=
  mean_le_const L (fun i => single_le_one hc (L.rate_nonneg i) ht hF0 hF1)

theorem rootFactor_pos {c : ℝ} (hc : 0 < c) : 0 < rootFactor L c :=
  mean_pos L (fun i => equilibrium_pos hc (L.rate_nonneg i))

theorem rootFactor_le_one {c : ℝ} (hc : 0 < c) : rootFactor L c ≤ 1 :=
  mean_le_const L (fun i => equilibrium_le_one hc (L.rate_nonneg i))

theorem rootFactor_lt_one_of_rate {c : ℝ} (hc : 0 < c)
    (j : Fin (n + 1)) (hj : 0 < L.rate j) : rootFactor L c < 1 := by
  have hstrict : equilibrium c (L.rate j) < 1 := by
    unfold equilibrium
    exact (div_lt_one (by linarith : 0 < c + 2 * L.rate j)).mpr (by linarith)
  have hm := mean_strict_mono L (fun i => equilibrium_le_one hc (L.rate_nonneg i)) j hstrict
  simpa [rootFactor] using hm

theorem nextFactor_lt_one_of_parent {c t F : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hF0 : 0 ≤ F) (hF1 : F < 1) : nextFactor L c t F < 1 := by
  have each : ∀ i, singleNext c (L.rate i) t F < 1 := by
    intro i
    have hs0 := survive_pos c (L.rate i) t
    have hs1 := survive_le_one hc (L.rate_nonneg i) ht
    have he1 := equilibrium_le_one hc (L.rate_nonneg i)
    have heprod := mul_le_mul_of_nonneg_right he1
      (by linarith : 0 ≤ 1 - survive c (L.rate i) t)
    have hgap := mul_pos hs0 (by linarith : 0 < 1 - F)
    unfold singleNext
    nlinarith
  have hm := mean_strict_mono L (fun i => (each i).le) 0 (each 0)
  simpa [nextFactor] using hm

theorem nextFactor_lt_one_of_rate {c t F : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (j : Fin (n + 1)) (hj : 0 < L.rate j) :
    nextFactor L c t F < 1 := by
  have he : equilibrium c (L.rate j) < 1 := by
    unfold equilibrium
    exact (div_lt_one (by linarith : 0 < c + 2 * L.rate j)).mpr (by linarith)
  have hs : survive c (L.rate j) t < 1 := by
    apply Real.exp_lt_one_iff.mpr
    nlinarith
  have hg := mul_pos (by linarith : 0 < 1 - equilibrium c (L.rate j))
    (by linarith : 0 < 1 - survive c (L.rate j) t)
  have hf := mul_nonneg (survive_pos c (L.rate j) t).le (by linarith : 0 ≤ 1 - F)
  have hstrict : singleNext c (L.rate j) t F < 1 := by
    unfold singleNext
    nlinarith
  have hm := mean_strict_mono L
    (fun i => single_le_one hc (L.rate_nonneg i) ht.le hF0 hF1) j hstrict
  simpa [nextFactor] using hm

theorem rootFactor_one_iff {c : ℝ} (hc : 0 < c) :
    rootFactor L c = 1 ↔ ∀ i, L.rate i = 0 := by
  constructor
  · intro h i
    by_contra hn
    have hr : 0 < L.rate i := lt_of_le_of_ne (L.rate_nonneg i) (Ne.symm hn)
    have hh := rootFactor_lt_one_of_rate L hc i hr
    linarith
  · intro hr
    simp [rootFactor, mean, equilibrium, hr, hc.ne', L.weight_sum]

theorem nextFactor_one_iff {c t F : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    nextFactor L c t F = 1 ↔ F = 1 ∧ ∀ i, L.rate i = 0 := by
  constructor
  · intro h
    have hF : F = 1 := by
      by_contra hn
      have hh := nextFactor_lt_one_of_parent L hc ht.le hF0 (lt_of_le_of_ne hF1 hn)
      linarith
    refine ⟨hF, fun i => ?_⟩
    by_contra hn
    have hr : 0 < L.rate i := lt_of_le_of_ne (L.rate_nonneg i) (Ne.symm hn)
    have hh := nextFactor_lt_one_of_rate L hc ht hF0 hF1 i hr
    linarith
  · rintro ⟨rfl, hr⟩
    unfold nextFactor
    have he : (fun i => singleNext c (L.rate i) t 1) = (fun _ => (1 : ℝ)) := by
      funext i
      rw [hr, single_zero_rate c t 1 hc.ne']
      ring
    rw [he, mean_const]

/-- The exact gain separates variation of edge attenuation from coalescence gain. -/
theorem mixture_gain_identity (c t F : ℝ) :
    nextFactor L c t F - (edgePass L t) ^ 2 * F =
      mean L (fun i => (pass (L.rate i) t - edgePass L t) ^ 2) * F +
      mean L (fun i => singleNext c (L.rate i) t F - (pass (L.rate i) t) ^ 2 * F) := by
  unfold edgePass nextFactor
  rw [variance_identity L (fun i => pass (L.rate i) t), mean_sub, mean_mul_const]
  ring

theorem mixture_floor {c t F : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hF : 0 ≤ F) :
    (edgePass L t) ^ 2 * ((1 - Real.exp (-c * t)) + Real.exp (-c * t) * F) ≤
      nextFactor L c t F := by
  let K := (1 - Real.exp (-c * t)) + Real.exp (-c * t) * F
  have hs : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hK : 0 ≤ K := by
    dsimp [K]
    exact add_nonneg (by linarith) (mul_nonneg (Real.exp_pos _).le hF)
  have hm := mean_mono L (fun i => single_floor (F := F) hc (L.rate_nonneg i) ht)
  rw [mean_mul_const] at hm
  have hv := mul_le_mul_of_nonneg_right (edgeSecond_ge L t) hK
  exact hv.trans hm

theorem nextFactor_ge {c t F : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    (edgePass L t) ^ 2 * F ≤ nextFactor L c t F := by
  have hm := mean_mono L (fun i => single_ge hc (L.rate_nonneg i) ht hF1)
  rw [mean_mul_const] at hm
  exact (mul_le_mul_of_nonneg_right (edgeSecond_ge L t) hF0).trans hm

theorem nextFactor_gt_of_parent {c t F : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hF0 : 0 ≤ F) (hF1 : F < 1) :
    (edgePass L t) ^ 2 * F < nextFactor L c t F := by
  have hm := mean_strict_mono L
    (fun i => single_ge hc (L.rate_nonneg i) ht.le hF1.le) 0
    (single_gt_of_parent hc (L.rate_nonneg 0) ht hF1)
  rw [mean_mul_const] at hm
  exact (mul_le_mul_of_nonneg_right (edgeSecond_ge L t) hF0).trans_lt hm

theorem nextFactor_gt_of_rate {c t F : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (j : Fin (n + 1)) (hj : 0 < L.rate j) :
    (edgePass L t) ^ 2 * F < nextFactor L c t F := by
  have hm := mean_strict_mono L
    (fun i => single_ge hc (L.rate_nonneg i) ht.le hF1) j
    (single_gt_of_rate hc hj ht hF1)
  rw [mean_mul_const] at hm
  exact (mul_le_mul_of_nonneg_right (edgeSecond_ge L t) hF0).trans_lt hm

theorem nextFactor_equality_iff {c t F : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    nextFactor L c t F = (edgePass L t) ^ 2 * F ↔
      F = 1 ∧ ∀ i, L.rate i = 0 := by
  constructor
  · intro h
    have hF : F = 1 := by
      by_contra hn
      have hlt : F < 1 := lt_of_le_of_ne hF1 hn
      have hh := nextFactor_gt_of_parent L hc ht hF0 hlt
      linarith
    refine ⟨hF, fun i => ?_⟩
    by_contra hn
    have hr : 0 < L.rate i := lt_of_le_of_ne (L.rate_nonneg i) (Ne.symm hn)
    have hh := nextFactor_gt_of_rate L hc ht hF0 hF1 i hr
    linarith
  · rintro ⟨rfl, hr⟩
    have hg : edgePass L t = 1 := by
      simp [edgePass, hr, pass, mean, L.weight_sum]
    have hn : nextFactor L c t 1 = 1 := by
      unfold nextFactor
      have he : (fun i => singleNext c (L.rate i) t 1) = (fun _ => (1 : ℝ)) := by
        funext i
        rw [hr, single_zero_rate c t 1 hc.ne']
        ring
      rw [he, mean_const]
    rw [hg, hn]
    norm_num

theorem twice_edgeLength {g child parent : ℝ} (hg : 0 < g) (hp : 0 < parent) :
    2 * edgeLength g child parent = Real.log child - Real.log (g ^ 2 * parent) := by
  rw [Real.log_mul (pow_ne_zero _ hg.ne') hp.ne', Real.log_pow]
  unfold edgeLength
  ring

theorem edgeLength_nonneg {g child parent : ℝ} (hg : 0 < g) (hp : 0 < parent)
    (h : g ^ 2 * parent ≤ child) : 0 ≤ edgeLength g child parent := by
  have hpos : 0 < g ^ 2 * parent := mul_pos (sq_pos_of_pos hg) hp
  have hl := Real.log_le_log hpos h
  have he := twice_edgeLength (child := child) hg hp
  linarith

theorem edgeLength_pos {g child parent : ℝ} (hg : 0 < g) (hp : 0 < parent)
    (h : g ^ 2 * parent < child) : 0 < edgeLength g child parent := by
  have hpos : 0 < g ^ 2 * parent := mul_pos (sq_pos_of_pos hg) hp
  have hl := Real.log_lt_log hpos h
  have he := twice_edgeLength (child := child) hg hp
  linarith

theorem edgeLength_zero_iff {g child parent : ℝ} (hg : 0 < g) (hc : 0 < child)
    (hp : 0 < parent) : edgeLength g child parent = 0 ↔ child = g ^ 2 * parent := by
  have he := twice_edgeLength (child := child) hg hp
  have hprod : 0 < g ^ 2 * parent := mul_pos (sq_pos_of_pos hg) hp
  constructor
  · intro h
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr hc) (Set.mem_Ioi.mpr hprod)
    linarith
  · intro h
    rw [h] at he ⊢
    linarith

theorem population_edge_zero_iff {c t F : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hF0 : 0 < F) (hF1 : F ≤ 1) :
    edgeLength (edgePass L t) (nextFactor L c t F) F = 0 ↔
      F = 1 ∧ ∀ i, L.rate i = 0 := by
  rw [edgeLength_zero_iff (edgePass_pos L t) (nextFactor_pos L hc ht.le hF0) hF0]
  exact nextFactor_equality_iff L hc ht hF0.le hF1

theorem population_edge_nonneg {c t F : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hF0 : 0 < F) (hF1 : F ≤ 1) :
    0 ≤ edgeLength (edgePass L t) (nextFactor L c t F) F :=
  edgeLength_nonneg (edgePass_pos L t) hF0 (nextFactor_ge L hc ht hF0.le hF1)

theorem pendant_edge_nonneg {t F : ℝ} (ht : 0 ≤ t) (hF0 : 0 < F) (hF1 : F ≤ 1) :
    0 ≤ edgeLength (edgePass L t) 1 F := by
  have hg0 := edgePass_pos L t
  have hg1 := edgePass_le_one L ht
  have hg2 : (edgePass L t) ^ 2 ≤ 1 := by nlinarith
  have hmul := mul_le_mul hg2 hF1 hF0.le (by norm_num : (0 : ℝ) ≤ 1)
  exact edgeLength_nonneg hg0 hF0 (by simpa using hmul)

theorem ancestralFactor_bounds (es : List (Edge n)) {root : ℝ}
    (hroot0 : 0 < root) (hroot1 : root ≤ 1) :
    0 < ancestralFactor es root ∧ ancestralFactor es root ≤ 1 := by
  induction es with
  | nil => exact ⟨hroot0, hroot1⟩
  | cons e es ih =>
    exact ⟨nextFactor_pos e.law e.coal_pos e.time_nonneg ih.1,
      nextFactor_le_one e.law e.coal_pos e.time_nonneg ih.1.le ih.2⟩

theorem ancestralFactor_lt_one (es : List (Edge n)) {root : ℝ}
    (hroot0 : 0 < root) (hroot1 : root < 1) : ancestralFactor es root < 1 := by
  induction es with
  | nil => exact hroot1
  | cons e es ih =>
    exact nextFactor_lt_one_of_parent e.law e.coal_pos e.time_nonneg
      (ancestralFactor_bounds es hroot0 hroot1.le).1.le ih

theorem ancestralFactor_one_iff (es : List (Edge n)) {root : ℝ}
    (hroot0 : 0 < root) (hroot1 : root ≤ 1)
    (ht : ∀ e ∈ es, 0 < e.time) :
    ancestralFactor es root = 1 ↔ root = 1 ∧ ∀ e ∈ es, ∀ i, e.law.rate i = 0 := by
  induction es with
  | nil => simp [ancestralFactor]
  | cons e es ih =>
    have hF := ancestralFactor_bounds es hroot0 hroot1
    have htail : ∀ f ∈ es, 0 < f.time := fun f hf => ht f (by simp [hf])
    change nextFactor e.law e.coal e.time (ancestralFactor es root) = 1 ↔ _
    rw [nextFactor_one_iff e.law e.coal_pos (ht e (by simp)) hF.1.le hF.2, ih htail]
    constructor
    · rintro ⟨⟨hr, hs⟩, he⟩
      refine ⟨hr, fun f hf => ?_⟩
      rcases List.mem_cons.mp hf with rfl | hf
      · exact he
      · exact hs f hf
    · rintro ⟨hr, hs⟩
      exact ⟨⟨hr, fun f hf => hs f (by simp [hf])⟩, hs e (by simp)⟩

/-- Mutation in the ancestral root population alone makes every positive-time
internal species edge strictly positive in the recovered metric. -/
theorem positive_edge_from_informative_root (rootLaw : RateLaw n) {rootCoal : ℝ}
    (hrootCoal : 0 < rootCoal) (j : Fin (n + 1)) (hj : 0 < rootLaw.rate j)
    (ancestry : List (Edge n)) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    0 < edgeLength (edgePass L t)
      (nextFactor L c t (ancestralFactor ancestry (rootFactor rootLaw rootCoal)))
      (ancestralFactor ancestry (rootFactor rootLaw rootCoal)) := by
  have hr0 := rootFactor_pos rootLaw hrootCoal
  have hr1 := rootFactor_lt_one_of_rate rootLaw hrootCoal j hj
  have hF0 := (ancestralFactor_bounds ancestry hr0 hr1.le).1
  have hF1 := ancestralFactor_lt_one ancestry hr0 hr1
  exact edgeLength_pos (edgePass_pos L t) hF0
    (nextFactor_gt_of_parent L hc ht hF0.le hF1)

end RandomRates
