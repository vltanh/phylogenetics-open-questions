import PairRates.Defs

namespace PairRates

theorem generator_jets (a b c y z : ℝ) :
    jet a b c y z 1 = -a ∧
    jet a b c y z 2 = a ^ 2 + defect2 a b c y z ∧
    jet a b c y z 3 = -a ^ 3 + defect3 a b c y z := by
  constructor
  · simp [jet, iterateGenerator, generator, unmerged]
  constructor
  · simp [jet, iterateGenerator, generator, unmerged, defect2]
    ring
  · simp [jet, iterateGenerator, generator, unmerged, defect3]
    ring

theorem defect_identity (a b c y z : ℝ) :
    defect3 a b c y z + (3 * a + b + c) * defect2 a b c y z =
      b * (y - a) ^ 2 + c * (z - a) ^ 2 := by
  unfold defect2 defect3
  ring

theorem pair_compatible_iff (a b c y z : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    PairCompatible a b c y z ↔
      (b = 0 ∨ y = a) ∧ (c = 0 ∨ z = a) := by
  constructor
  · rintro ⟨h2, h3⟩
    have hsum : b * (y - a) ^ 2 + c * (z - a) ^ 2 = 0 := by
      have h := defect_identity a b c y z
      rw [h2, h3] at h
      linarith
    have hbterm : 0 ≤ b * (y - a) ^ 2 := mul_nonneg hb (sq_nonneg _)
    have hcterm : 0 ≤ c * (z - a) ^ 2 := mul_nonneg hc (sq_nonneg _)
    have hby : b * (y - a) ^ 2 = 0 := by linarith
    have hcz : c * (z - a) ^ 2 = 0 := by linarith
    constructor
    · rcases mul_eq_zero.mp hby with h | h
      · exact Or.inl h
      · right
        nlinarith [sq_nonneg (y - a)]
    · rcases mul_eq_zero.mp hcz with h | h
      · exact Or.inl h
      · right
        nlinarith [sq_nonneg (z - a)]
  · rintro ⟨hby, hcz⟩
    rcases hby with hb0 | hy
    · rcases hcz with hc0 | hz
      · subst b
        subst c
        constructor <;> dsimp [defect2, defect3] <;> ring
      · subst b
        subst z
        constructor <;> dsimp [defect2, defect3] <;> ring
    · rcases hcz with hc0 | hz
      · subst y
        subst c
        constructor <;> dsimp [defect2, defect3] <;> ring
      · subst y
        subst z
        constructor <;> dsimp [defect2, defect3] <;> ring

theorem merged_iterates_zero (a b c y z : ℝ) (k : ℕ) :
    iterateGenerator a b c y z k .merged = 0 := by
  cases k <;> rfl

theorem left_iterates (a b c y z : ℝ) (k : ℕ) :
    iterateGenerator a b c y z k .left = (-y) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change y * (iterateGenerator a b c y z k .merged -
      iterateGenerator a b c y z k .left) = (-y) ^ (k + 1)
    rw [merged_iterates_zero, ih, pow_succ]
    ring

theorem right_iterates (a b c y z : ℝ) (k : ℕ) :
    iterateGenerator a b c y z k .right = (-z) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change z * (iterateGenerator a b c y z k .merged -
      iterateGenerator a b c y z k .right) = (-z) ^ (k + 1)
    rw [merged_iterates_zero, ih, pow_succ]
    ring

theorem all_orders_of_pair_compatible (a b c y z : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h : PairCompatible a b c y z) :
    ∀ k : ℕ, jet a b c y z k = (-a) ^ k := by
  obtain ⟨hby, hcz⟩ := (pair_compatible_iff a b c y z hb hc).mp h
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have hby' : b * (-y) ^ k = b * (-a) ^ k := by
      rcases hby with hb0 | hy
      · simp [hb0]
      · rw [hy]
    have hcz' : c * (-z) ^ k = c * (-a) ^ k := by
      rcases hcz with hc0 | hz
      · simp [hc0]
      · rw [hz]
    change iterateGenerator a b c y z k .separate = (-a) ^ k at ih
    change a * (iterateGenerator a b c y z k .merged -
      iterateGenerator a b c y z k .separate) +
      b * (iterateGenerator a b c y z k .left -
      iterateGenerator a b c y z k .separate) +
      c * (iterateGenerator a b c y z k .right -
      iterateGenerator a b c y z k .separate) = (-a) ^ (k + 1)
    rw [merged_iterates_zero, left_iterates, right_iterates, ih, pow_succ]
    nlinarith [hby', hcz']

theorem all_orders_iff (a b c y z : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (∀ k : ℕ, jet a b c y z k = (-a) ^ k) ↔ PairCompatible a b c y z := by
  constructor
  · intro h
    obtain ⟨_, hj2, hj3⟩ := generator_jets a b c y z
    have h2 := h 2
    have h3 := h 3
    rw [hj2] at h2
    rw [hj3] at h3
    constructor <;> nlinarith
  · exact all_orders_of_pair_compatible a b c y z hb hc

theorem triple_compatible_iff (a b c x y z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    TripleCompatible a b c x y z ↔ LocalRule a b c x y z := by
  rw [TripleCompatible,
    pair_compatible_iff a b c y z hb hc,
    pair_compatible_iff b a c x z ha hc,
    pair_compatible_iff c a b x y ha hb]
  constructor
  · rintro ⟨⟨hby, hcz⟩, ⟨hax, hcz'⟩, hax', hby'⟩
    constructor
    · by_cases h : a = 0
      · exact Or.inl h
      · exact Or.inr ⟨hax.resolve_left h,
          (hax.resolve_left h).symm.trans (hax'.resolve_left h)⟩
    constructor
    · by_cases h : b = 0
      · exact Or.inl h
      · exact Or.inr ⟨hby.resolve_left h,
          (hby.resolve_left h).symm.trans (hby'.resolve_left h)⟩
    · by_cases h : c = 0
      · exact Or.inl h
      · exact Or.inr ⟨hcz.resolve_left h,
          (hcz.resolve_left h).symm.trans (hcz'.resolve_left h)⟩
  · rintro ⟨ha', hb', hc'⟩
    have hax : a = 0 ∨ x = b := ha'.imp_right And.left
    have hax' : a = 0 ∨ x = c := ha'.imp_right (fun h => h.1.trans h.2)
    have hby : b = 0 ∨ y = a := hb'.imp_right And.left
    have hby' : b = 0 ∨ y = c := hb'.imp_right (fun h => h.1.trans h.2)
    have hcz : c = 0 ∨ z = a := hc'.imp_right And.left
    have hcz' : c = 0 ∨ z = b := hc'.imp_right (fun h => h.1.trans h.2)
    exact ⟨⟨hby, hcz⟩, ⟨hax, hcz'⟩, hax', hby'⟩

theorem positive_rigidity (a b c x y z : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    TripleCompatible a b c x y z ↔
      a = b ∧ b = c ∧ x = a ∧ y = a ∧ z = a := by
  rw [triple_compatible_iff a b c x y z ha.le hb.le hc.le]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨hx, hbc⟩ := h1.resolve_left (ne_of_gt ha)
    obtain ⟨hy, hac⟩ := h2.resolve_left (ne_of_gt hb)
    obtain ⟨hz, hab⟩ := h3.resolve_left (ne_of_gt hc)
    exact ⟨hab, hbc, hx.trans hab.symm, hy, hz⟩
  · rintro ⟨hab, hbc, hx, hy, hz⟩
    exact ⟨Or.inr ⟨hx.trans hab, hbc⟩,
      Or.inr ⟨hy, hab.trans hbc⟩, Or.inr ⟨hz, hab⟩⟩

theorem extension_iff (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    HasExtension a b c ↔ InitialRule a b c := by
  constructor
  · rintro ⟨x, y, z, _, _, _, h⟩
    obtain ⟨h1, h2, h3⟩ := (triple_compatible_iff a b c x y z ha hb hc).mp h
    exact ⟨h1.imp_right And.right, h2.imp_right And.right, h3.imp_right And.right⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨b, a, a, hb, ha, ha, ?_⟩
    apply (triple_compatible_iff a b c b a a ha hb hc).mpr
    exact ⟨h1.imp_right (fun h => ⟨rfl, h⟩),
      h2.imp_right (fun h => ⟨rfl, h⟩), h3.imp_right (fun h => ⟨rfl, h⟩)⟩

theorem second_order_products (a b c x y z : ℝ)
    (h1 : defect2 a b c y z = 0)
    (h2 : defect2 b a c x z = 0)
    (h3 : defect2 c a b x y = 0) :
    a * x = b * c ∧ b * y = a * c ∧ c * z = a * b := by
  dsimp [defect2] at h1 h2 h3
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem second_order_unique (a b c x y z : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h1 : defect2 a b c y z = 0)
    (h2 : defect2 b a c x z = 0)
    (h3 : defect2 c a b x y = 0) :
    x = b * c / a ∧ y = a * c / b ∧ z = a * b / c := by
  obtain ⟨hx, hy, hz⟩ := second_order_products a b c x y z h1 h2 h3
  constructor
  · apply (eq_div_iff ha).mpr
    nlinarith
  constructor
  · apply (eq_div_iff hb).mpr
    nlinarith
  · apply (eq_div_iff hc).mpr
    nlinarith

theorem second_order_calibration (a b c : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    defect2 a b c (a * c / b) (a * b / c) = 0 ∧
    defect2 b a c (b * c / a) (a * b / c) = 0 ∧
    defect2 c a b (b * c / a) (a * c / b) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold defect2 <;> field_simp [ha, hb, hc] <;> ring

theorem third_defect_nonnegative (a b c y z : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h2 : defect2 a b c y z = 0) : 0 ≤ defect3 a b c y z := by
  have h := defect_identity a b c y z
  rw [h2] at h
  have h1 := mul_nonneg hb (sq_nonneg (y - a))
  have h2' := mul_nonneg hc (sq_nonneg (z - a))
  linarith

theorem sharp_order_witness :
    defect2 1 1 2 2 (1 / 2) = 0 ∧
    defect2 1 1 2 2 (1 / 2) = 0 ∧
    defect2 2 1 1 2 2 = 0 ∧
    defect3 1 1 2 2 (1 / 2) = (3 / 2 : ℝ) := by
  norm_num [defect2, defect3]

theorem kernel_characterization {α : Type*} (q : α → α → ℝ)
    (hsym : ∀ i j, q i j = q j i) (hnonneg : ∀ i j, 0 ≤ q i j) :
    KernelCompatible q ↔ CliqueKernel q := by
  constructor
  · intro h i j k hij hik hjk
    have ht := (extension_iff (q i j) (q i k) (q j k)
      (hnonneg i j) (hnonneg i k) (hnonneg j k)).mp (h i j k hij hik hjk)
    exact ht.1
  · intro h i j k hij hik hjk
    apply (extension_iff (q i j) (q i k) (q j k)
      (hnonneg i j) (hnonneg i k) (hnonneg j k)).mpr
    refine ⟨h i j k hij hik hjk, ?_, ?_⟩
    · have ht := h i k j hik hij hjk.symm
      simpa only [hsym k j] using ht
    · have ht := h j k i hjk hij.symm hik.symm
      simpa only [hsym j i, hsym k i] using ht

theorem component_equivalence {α : Type*} (q : α → α → ℝ)
    (hsym : ∀ i j, q i j = q j i) (h : CliqueKernel q) :
    Equivalence (SameComponent q) := by
  constructor
  · intro i
    exact Or.inl rfl
  · intro i j hij
    rcases hij with hij | hij
    · exact Or.inl hij.symm
    · right
      rw [hsym j i]
      exact hij
  · intro i j k hij hjk
    rcases hij with rfl | hij
    · exact hjk
    rcases hjk with rfl | hjk
    · exact Or.inr hij
    by_cases hik : i = k
    · exact Or.inl hik
    by_cases hij' : i = j
    · subst j
      exact Or.inr hjk
    by_cases hjk' : j = k
    · subst k
      exact Or.inr hij
    right
    have hrow := (h i j k hij' hik hjk').resolve_left (ne_of_gt hij)
    rw [hrow]
    exact hjk

theorem clique_triangle_uniform {α : Type*} (q : α → α → ℝ)
    (hsym : ∀ i j, q i j = q j i) (h : CliqueKernel q)
    (i j k : α) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hp : 0 < q i j) (hp' : 0 < q i k) :
    q i j = q i k ∧ q i k = q j k := by
  have heq := (h i j k hij hik hjk).resolve_left (ne_of_gt hp)
  have heq' := (h i k j hik hij hjk.symm).resolve_left (ne_of_gt hp')
  rw [hsym k j] at heq'
  exact ⟨heq'.trans heq.symm, heq⟩

theorem component_star_uniform {α : Type*} (q : α → α → ℝ)
    (hsym : ∀ i j, q i j = q j i) (h : CliqueKernel q)
    (i j k : α) (hij : i ≠ j) (hik : i ≠ k)
    (hcj : SameComponent q i j) (hck : SameComponent q i k) :
    q i j = q i k := by
  by_cases hjk : j = k
  · subst k
    rfl
  · exact (clique_triangle_uniform q hsym h i j k hij hik hjk
      (hcj.resolve_left hij) (hck.resolve_left hik)).1

theorem component_edge_uniform {α : Type*} (q : α → α → ℝ)
    (hsym : ∀ i j, q i j = q j i) (h : CliqueKernel q)
    (i j k l : α) (hij : i ≠ j) (hkl : k ≠ l)
    (hcj : SameComponent q i j) (hck : SameComponent q i k)
    (hcl : SameComponent q i l) : q i j = q k l := by
  by_cases hik : i = k
  · subst k
    exact component_star_uniform q hsym h i j l hij hkl hcj hcl
  by_cases hil : i = l
  · subst l
    rw [hsym k i]
    exact component_star_uniform q hsym h i j k hij hkl.symm hcj hck
  have hstar := component_star_uniform q hsym h i j k hij hik hcj hck
  have htriangle := clique_triangle_uniform q hsym h i k l hik hil hkl
    (hck.resolve_left hik) (hcl.resolve_left hil)
  exact hstar.trans (htriangle.1.trans htriangle.2)

theorem different_components_zero {α : Type*} (q : α → α → ℝ)
    (hnonneg : ∀ i j, 0 ≤ q i j) (i j : α)
    (h : ¬ SameComponent q i j) : q i j = 0 := by
  have hnot : ¬ 0 < q i j := fun hp => h (Or.inr hp)
  exact le_antisymm (le_of_not_gt hnot) (hnonneg i j)

end PairRates
