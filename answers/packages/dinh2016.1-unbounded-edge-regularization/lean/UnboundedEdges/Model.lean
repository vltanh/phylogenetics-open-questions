import UnboundedEdges.Defs

noncomputable section
open scoped BigOperators

namespace UnboundedEdges

variable {S E A : Type*} [Fintype S] [DecidableEq S]

lemma average_const (π : Stationary S) (b : ℝ) : average π (fun _ => b) = b := by
  simp [average, ← Finset.sum_mul, π.total]

lemma average_bounds (π : Stationary S) {f : S → ℝ} {a b : ℝ}
    (h : ∀ s, a ≤ f s ∧ f s ≤ b) :
    a ≤ average π f ∧ average π f ≤ b := by
  constructor
  · calc a = average π (fun _ => a) := (average_const π a).symm
         _ ≤ average π f := Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (h s).1 (π.nonneg s))
  · calc average π f ≤ average π (fun _ => b) :=
           Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (h s).2 (π.nonneg s))
         _ = b := average_const π b

lemma average_abs (π : Stationary S) {f g : S → ℝ} {b : ℝ}
    (h : ∀ s, |f s - g s| ≤ b) : |average π f - average π g| ≤ b := by
  calc
    |average π f - average π g| = |∑ s, π.prob s * (f s - g s)| := by
      congr 1; simp [average, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ s, |π.prob s * (f s - g s)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s, π.prob s * |f s - g s| := by
      apply Finset.sum_congr rfl; intro s _; rw [abs_mul, abs_of_nonneg (π.nonneg s)]
    _ ≤ ∑ s, π.prob s * b := Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (h s) (π.nonneg s))
    _ = b := average_const π b

lemma refresh_bounds (π : Stationary S) {x a b : ℝ} (hx : 0 ≤ x ∧ x ≤ 1)
    {f : S → ℝ} (hf : ∀ s, a ≤ f s ∧ f s ≤ b) (s : S) :
    a ≤ refresh π x f s ∧ refresh π x f s ≤ b := by
  obtain ⟨hl, hu⟩ := average_bounds π hf
  have h1 := mul_le_mul_of_nonneg_left (hf s).1 hx.1
  have h2 := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hx.2)
  have h3 := mul_le_mul_of_nonneg_left (hf s).2 hx.1
  have h4 := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hx.2)
  constructor <;> dsimp [refresh] <;> nlinarith

lemma refresh_same_abs (π : Stationary S) {x b : ℝ} (hx : 0 ≤ x ∧ x ≤ 1)
    {f g : S → ℝ} (h : ∀ s, |f s - g s| ≤ b) (s : S) :
    |refresh π x f s - refresh π x g s| ≤ b := by
  have hav := average_abs π h
  calc
    |refresh π x f s - refresh π x g s| =
        |x * (f s - g s) + (1 - x) * (average π f - average π g)| := by congr 1; unfold refresh; ring
    _ ≤ |x * (f s - g s)| + |(1 - x) * (average π f - average π g)| := abs_add_le _ _
    _ = x * |f s - g s| + (1 - x) * |average π f - average π g| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hx.1, abs_of_nonneg (sub_nonneg.mpr hx.2)]
    _ ≤ x * b + (1 - x) * b := add_le_add
      (mul_le_mul_of_nonneg_left (h s) hx.1)
      (mul_le_mul_of_nonneg_left hav (sub_nonneg.mpr hx.2))
    _ = b := by ring

lemma refresh_parameter_abs (π : Stationary S) {x z : ℝ} {f : S → ℝ}
    (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1) (s : S) :
    |refresh π x f s - refresh π z f s| ≤ |x - z| := by
  have hav := average_bounds π hf
  have hunit : |f s - average π f| ≤ 1 := abs_le.mpr ⟨by linarith [(hf s).1], by linarith [(hf s).2]⟩
  calc
    |refresh π x f s - refresh π z f s| = |(x - z) * (f s - average π f)| := by
      congr 1; unfold refresh; ring
    _ = |x - z| * |f s - average π f| := abs_mul _ _
    _ ≤ |x - z| * 1 := mul_le_mul_of_nonneg_left hunit (abs_nonneg _)
    _ = |x - z| := mul_one _

lemma refresh_abs (π : Stationary S) {x z b : ℝ} (hz : 0 ≤ z ∧ z ≤ 1)
    {f g : S → ℝ} (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1)
    (hfg : ∀ s, |f s - g s| ≤ b) (s : S) :
    |refresh π x f s - refresh π z g s| ≤ |x - z| + b := by
  exact (abs_sub_le _ _ _).trans (add_le_add (refresh_parameter_abs π hf s)
    (refresh_same_abs π hz hfg s))

lemma leaf_fidelity {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) {z : E → ℝ}
    (hz : Cube z) (e : E) : 0 ≤ u * z e ∧ u * z e ≤ 1 := by
  constructor
  · exact mul_nonneg hu.1 (hz e).1
  · exact (mul_le_mul_of_nonneg_left (hz e).2 hu.1).trans (by simpa using hu.2)

theorem prune_bounds (π : Stationary S) {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1)
    {z : E → ℝ} (hz : Cube z) (y : A → S) (t : Tree E A) (s : S) :
    floorProb π u t.leaves ≤ prune π u z y t s ∧ prune π u z y t s ≤ 1 := by
  induction t generalizing s with
  | leaf e a =>
      have hav : average π (fun v => if v = y a then (1 : ℝ) else 0) = π.prob (y a) := by
        simp [average]
      have hlo : (1 - u) * π.lower ≤ (1 - u * z e) * π.prob (y a) := by
        have hcoeff : 1 - u ≤ 1 - u * z e := by nlinarith [(hz e).2]
        exact mul_le_mul hcoeff (π.lower_le _) π.lower_pos.le
          (sub_nonneg.mpr (leaf_fidelity hu hz e).2)
      constructor
      · simp only [Tree.leaves, floorProb, pow_one, prune, refresh, hav]
        split_ifs <;> nlinarith [(leaf_fidelity hu hz e).1]
      · exact (refresh_bounds π (a := 0) (b := 1) (leaf_fidelity hu hz e)
          (f := fun v => if v = y a then (1 : ℝ) else 0)
          (fun v => by split_ifs <;> norm_num) s).2
  | fork e l r ihl ihr =>
      have hcl : 0 ≤ floorProb π u l.leaves := pow_nonneg
        (mul_nonneg (sub_nonneg.mpr hu.2) π.lower_pos.le) _
      have hcr : 0 ≤ floorProb π u r.leaves := pow_nonneg
        (mul_nonneg (sub_nonneg.mpr hu.2) π.lower_pos.le) _
      have hp (v : S) : floorProb π u (l.leaves + r.leaves) ≤
          prune π u z y l v * prune π u z y r v ∧
          prune π u z y l v * prune π u z y r v ≤ 1 := by
        constructor
        · simpa [floorProb, pow_add] using mul_le_mul (ihl v).1 (ihr v).1 hcr (hcl.trans (ihl v).1)
        · exact (mul_le_mul (ihl v).2 (ihr v).2 (hcr.trans (ihr v).1) (by norm_num)).trans_eq (one_mul 1)
      exact refresh_bounds π (hz e) hp s

theorem site_bounds (π : Stationary S) {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1)
    {z : E → ℝ} (hz : Cube z) (y : A → S) (t : Tree E A) :
    floorProb π u t.leaves ≤ siteProb π u t z y ∧ siteProb π u t z y ≤ 1 :=
  average_bounds π (prune_bounds π hu hz y t)

lemma product_abs {a b c d : ℝ} (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) :
    |a * b - c * d| ≤ |a - c| + |b - d| := by
  calc
    |a * b - c * d| = |(a - c) * b + c * (b - d)| := by congr 1; ring
    _ ≤ |(a - c) * b| + |c * (b - d)| := abs_add_le _ _
    _ = |a - c| * b + c * |b - d| := by rw [abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_nonneg hc.1]
    _ ≤ |a - c| * 1 + 1 * |b - d| := add_le_add
      (mul_le_mul_of_nonneg_left hb.2 (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hc.2 (abs_nonneg _))
    _ = |a - c| + |b - d| := by ring

theorem prune_lipschitz (π : Stationary S) {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1)
    {z w : E → ℝ} (hz : Cube z) (hw : Cube w) {δ : ℝ} (hδ : 0 ≤ δ)
    (hzw : ∀ e, |z e - w e| ≤ δ) (y : A → S) (t : Tree E A) (s : S) :
    |prune π u z y t s - prune π u w y t s| ≤ t.edges * δ := by
  have nonneg (v : E → ℝ) (hv : Cube v) (a : Tree E A) (s : S) :
      0 ≤ prune π u v y a s := (pow_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) π.lower_pos.le) _).trans
        (prune_bounds π hu hv y a s).1
  induction t generalizing s with
  | leaf e a =>
      have h := refresh_parameter_abs π (x := u * z e) (z := u * w e)
        (f := fun v => if v = y a then (1 : ℝ) else 0)
        (fun v => by split_ifs <;> norm_num) s
      have hmul : |u * z e - u * w e| ≤ δ := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hu.1]
        exact (mul_le_mul_of_nonneg_left (hzw e) hu.1).trans (by nlinarith)
      simpa [prune, Tree.edges] using h.trans hmul
  | fork e l r ihl ihr =>
      have hf (v : S) : 0 ≤ prune π u z y l v * prune π u z y r v ∧
          prune π u z y l v * prune π u z y r v ≤ 1 := by
        exact ⟨mul_nonneg (nonneg z hz l v) (nonneg z hz r v),
          (mul_le_mul (prune_bounds π hu hz y l v).2 (prune_bounds π hu hz y r v).2
            (nonneg z hz r v) (by norm_num)).trans_eq (one_mul 1)⟩
      have hfg (v : S) : |prune π u z y l v * prune π u z y r v -
          prune π u w y l v * prune π u w y r v| ≤ (l.edges : ℝ) * δ + r.edges * δ :=
        (product_abs ⟨nonneg z hz r v, (prune_bounds π hu hz y r v).2⟩
          ⟨nonneg w hw l v, (prune_bounds π hu hw y l v).2⟩).trans (add_le_add (ihl v) (ihr v))
      have h := (refresh_abs π (hw e) hf hfg s).trans (add_le_add_left (hzw e) _)
      simpa [prune, Tree.edges, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc] using h

theorem site_lipschitz (π : Stationary S) {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1)
    {z w : E → ℝ} (hz : Cube z) (hw : Cube w) {δ : ℝ} (hδ : 0 ≤ δ)
    (hzw : ∀ e, |z e - w e| ≤ δ) (y : A → S) (t : Tree E A) :
    |siteProb π u t z y - siteProb π u t w y| ≤ t.edges * δ :=
  average_abs π (prune_lipschitz π hu hz hw hδ hzw y t)

theorem edge_count (t : Tree E A) : t.edges + 1 = 2 * t.leaves := by
  induction t with
  | leaf e a => simp [Tree.edges, Tree.leaves]
  | fork e l r ihl ihr => simp only [Tree.edges, Tree.leaves]; omega

/-- The kernel represented by refresh, exposing the Markov interpretation. -/
theorem refresh_kernel (π : Stationary S) (x : ℝ) (f : S → ℝ) (s : S) :
    refresh π x f s = ∑ v, (x * (if s = v then 1 else 0) + (1 - x) * π.prob v) * f v := by
  simp [refresh, average, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    mul_assoc, eq_comm]

lemma floor_pos (π : Stationary S) {u : ℝ} (hu : u < 1) (n : ℕ) :
    0 < floorProb π u n := pow_pos (mul_pos (sub_pos.mpr hu) π.lower_pos) _

lemma floor_lt_one [Nonempty S] (π : Stationary S) {u : ℝ}
    (hu : 0 < u ∧ u < 1) {n : ℕ} (hn : 0 < n) : floorProb π u n < 1 := by
  let s : S := Classical.choice inferInstance
  have hp : π.prob s ≤ 1 := by
    calc π.prob s ≤ ∑ v, π.prob v := Finset.single_le_sum (fun v _ => π.nonneg v) (Finset.mem_univ s)
         _ = 1 := π.total
  have hc : (1 - u) * π.lower < 1 := by
    have hm := mul_le_mul_of_nonneg_left ((π.lower_le s).trans hp) (sub_pos.mpr hu.2).le
    nlinarith
  exact pow_lt_one₀ (mul_nonneg (sub_pos.mpr hu.2).le π.lower_pos.le) hc (Nat.ne_of_gt hn)

lemma log_lipschitz {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / a := by
  have hp : 0 < x := ha.trans_le hx
  have hq : 0 < y := ha.trans_le hy
  have one_way (x y : ℝ) (hp : 0 < x) (hq : 0 < y)
      (hy : a ≤ y) (hxy : y ≤ x) : Real.log x - Real.log y ≤ (x - y) / a := by
    have hl : 0 ≤ Real.log x - Real.log y := sub_nonneg.mpr (Real.log_le_log hq hxy)
    have h := Real.log_le_sub_one_of_pos (div_pos hp hq)
    rw [Real.log_div hp.ne' hq.ne'] at h
    have hm := mul_le_mul_of_nonneg_right h hq.le
    have heq : (x / y - 1) * y = x - y := by field_simp [hq.ne']
    rw [heq] at hm
    apply (le_div_iff₀ ha).mpr
    exact (mul_le_mul_of_nonneg_left hy hl).trans hm
  rcases le_total y x with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hq hxy)), abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact one_way x y hp hq hy hxy
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hp hyx)), abs_of_nonpos (sub_nonpos.mpr hyx)]
    simpa only [neg_sub] using one_way y x hq hp hx hyx

theorem loss_bounds (π : Stationary S) {u : ℝ} (hu : 0 ≤ u ∧ u < 1)
    {z : E → ℝ} (hz : Cube z) (y : A → S) (t : Tree E A) :
    0 ≤ loss π u t z y ∧ loss π u t z y ≤ -Real.log (floorProb π u t.leaves) := by
  obtain ⟨hl, hh⟩ := site_bounds π ⟨hu.1, hu.2.le⟩ hz y t
  have hp := (floor_pos π hu.2 t.leaves).trans_le hl
  constructor
  · exact neg_nonneg.mpr (Real.log_nonpos hp.le hh)
  · exact neg_le_neg (Real.log_le_log (floor_pos π hu.2 t.leaves) hl)

theorem loss_lipschitz (π : Stationary S) {u : ℝ} (hu : 0 ≤ u ∧ u < 1)
    {z w : E → ℝ} (hz : Cube z) (hw : Cube w) {δ : ℝ} (hδ : 0 ≤ δ)
    (hzw : ∀ e, |z e - w e| ≤ δ) (y : A → S) (t : Tree E A) :
    |loss π u t z y - loss π u t w y| ≤ t.edges * δ / floorProb π u t.leaves := by
  have h := log_lipschitz (floor_pos π hu.2 t.leaves)
    (site_bounds π ⟨hu.1, hu.2.le⟩ hz y t).1
    (site_bounds π ⟨hu.1, hu.2.le⟩ hw y t).1
  have hh := div_le_div_of_nonneg_right (site_lipschitz π ⟨hu.1, hu.2.le⟩ hz hw hδ hzw y t)
    (floor_pos π hu.2 t.leaves).le
  simpa only [loss, neg_sub_neg, abs_sub_comm] using h.trans hh

end UnboundedEdges
