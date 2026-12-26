import MSTCertificates.Certificates

open scoped BigOperators

namespace MSTCertificates

variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- A vertex-charge lower bound for terminal-only trees. The anchor is arbitrary,
not necessarily the structural root, so this covers every spanning-tree topology. -/
theorem Tree.cover_charge (hd : DistanceLaw d) (w : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) (t : Tree α) :
    (∀ x ∈ t.nodes, ∀ y ∈ t.nodes, x ≠ y → w y ≤ d x y) →
    ∀ r ∈ t.nodes, (∑ x ∈ t.nodes, w x) ≤ t.cost d + w r := by
  induction t with
  | tip a =>
      intro _ r hr
      have he : r = a := by simpa [Tree.nodes] using hr
      subst r
      simp [Tree.nodes, Tree.cost]
  | graft t u ih₁ ih₂ =>
      intro hcharge r hr
      have ht : ∀ x ∈ t.nodes, ∀ y ∈ t.nodes, x ≠ y → w y ≤ d x y := by
        intro x hx y hy hne
        exact hcharge x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy) hne
      have hu : ∀ x ∈ u.nodes, ∀ y ∈ u.nodes, x ≠ y → w y ≤ d x y := by
        intro x hx y hy hne
        exact hcharge x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy) hne
      have hi : 0 ≤ ∑ x ∈ t.nodes ∩ u.nodes, w x :=
        Finset.sum_nonneg (fun x _ => hw x)
      have hs : (∑ x ∈ t.nodes ∪ u.nodes, w x) + (∑ x ∈ t.nodes ∩ u.nodes, w x) =
          (∑ x ∈ t.nodes, w x) + (∑ x ∈ u.nodes, w x) := Finset.sum_union_inter
      have hy : w u.root ≤ d t.root u.root + ∑ x ∈ t.nodes ∩ u.nodes, w x := by
        by_cases he : t.root = u.root
        · have hm : u.root ∈ t.nodes ∩ u.nodes := by
            exact Finset.mem_inter.mpr ⟨he ▸ t.root_mem, u.root_mem⟩
          have hle : w u.root ≤ ∑ x ∈ t.nodes ∩ u.nodes, w x :=
            Finset.single_le_sum (fun x _ => hw x) hm
          rw [he, hd.self]
          simpa using hle
        · have hle := hcharge t.root (Finset.mem_union_left _ t.root_mem)
            u.root (Finset.mem_union_right _ u.root_mem) he
          linarith
      have hx : w t.root ≤ d t.root u.root + ∑ x ∈ t.nodes ∩ u.nodes, w x := by
        by_cases he : t.root = u.root
        · simpa [he] using hy
        · have hle := hcharge u.root (Finset.mem_union_right _ u.root_mem)
            t.root (Finset.mem_union_left _ t.root_mem) (Ne.symm he)
          rw [hd.symm u.root t.root] at hle
          linarith
      rcases Finset.mem_union.mp hr with hr | hr
      · have h₁ := ih₁ ht r hr
        have h₂ := ih₂ hu u.root u.root_mem
        simp only [Tree.nodes, Tree.cost]
        linarith
      · have h₁ := ih₁ ht t.root t.root_mem
        have h₂ := ih₂ hu r hr
        simp only [Tree.nodes, Tree.cost]
        linarith

theorem star_distance_law (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    DistanceLaw (starDistance m a b) := by
  have hr : ∀ x : StarPoint m, 0 ≤ radius m a b x := by
    intro x
    rcases x with _ | (i | q) <;> simp [radius, ha, hb]
  constructor
  · intro x y
    unfold starDistance
    split_ifs
    · exact le_refl 0
    · exact add_nonneg (hr x) (hr y)
  · intro x
    simp [starDistance]
  · intro x y
    simp only [starDistance, eq_comm]
    split_ifs <;> ring
  · intro x y z
    by_cases hxy : x = y
    · subst y; simp [starDistance]
    by_cases hyz : y = z
    · subst z; simp [starDistance]
    by_cases hxz : x = z
    · subst z
      simp [starDistance, hxy, Ne.symm hxy]
      linarith [hr x, hr y]
    · simp only [starDistance, if_neg hxy, if_neg hyz, if_neg hxz]
      linarith [hr y]

@[simp] theorem mem_starTerminals (m : ℕ) (x : StarPoint m) :
    x ∈ starTerminals m ↔ x ≠ none := by
  cases x <;> simp [starTerminals]

@[simp] theorem anchor_mem (m : ℕ) (hm : 0 < m) : anchor m hm ∈ starTerminals m := by
  simp [anchor]

theorem star_terminal_sum (m : ℕ) (f : StarPoint m → ℝ) :
    (∑ x ∈ starTerminals m, f x) = ∑ y : StarLeaf m, f (some y) := by
  unfold starTerminals
  exact Finset.sum_image (Option.some_injective _).injOn

theorem radius_sum (m : ℕ) (a b : ℝ) :
    (∑ x ∈ starTerminals m, radius m a b x) = (m : ℝ) * a + 2 * b := by
  rw [star_terminal_sum, Fintype.sum_sum_type]
  simp [radius, two_mul]

theorem star_terminals_card (m : ℕ) : (starTerminals m).card = m + 2 := by
  rw [starTerminals, Finset.card_image_of_injective _ (Option.some_injective _)]
  simp [Fintype.card_sum, StarLeaf]

theorem star_charge_sum (m : ℕ) (hm : 0 < m) (a b : ℝ) :
    (∑ x ∈ starTerminals m, starCharge m hm a b x) = 2 * (m : ℝ) * a + 2 * b := by
  have hp : ∀ x ∈ starTerminals m,
      starCharge m hm a b x + (if x = anchor m hm then 2 * a else 0) =
        radius m a b x + a := by
    intro x hx
    by_cases he : x = anchor m hm
    · subst x
      simp [starCharge, anchor, radius, two_mul]
    · cases x with
      | none => simpa using hx
      | some y => simp [starCharge, he]
  have hs := Finset.sum_congr rfl hp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, radius_sum] at hs
  have he : (∑ x ∈ starTerminals m, if x = anchor m hm then 2 * a else 0) = 2 * a := by
    exact Finset.sum_ite_eq_of_mem' _ _ _ (anchor_mem m hm)
  rw [he] at hs
  simp only [Finset.sum_const, nsmul_eq_mul, star_terminals_card, Nat.cast_add, Nat.cast_ofNat] at hs
  linarith

/-- Paper Theorem 5(a): the diameter of the extremal family. -/
theorem sharp_star_diameter (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IsDiameter (starDistance m a b) (starTerminals m) (2 * b) := by
  have hb : 0 ≤ b := le_trans ha hab
  have hr : ∀ x ∈ starTerminals m, radius m a b x ≤ b := by
    intro x hx
    rcases x with _ | (i | q)
    · simpa using hx
    · exact hab
    · exact le_refl b
  constructor
  · intro x hx y hy
    unfold starDistance
    split_ifs
    · linarith
    · linarith [hr x hx, hr y hy]
  · refine ⟨some (.inr false), by simp, some (.inr true), by simp, ?_⟩
    simp [starDistance, radius, two_mul]

/-- Paper Theorem 5(b): the true terminal-only MST, for every topology. -/
theorem sharp_star_mst (m : ℕ) (hm : 0 < m) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IsMST (starDistance m a b) (starTerminals m) (2 * (m : ℝ) * a + 2 * b) := by
  let d := starDistance m a b
  let w := starCharge m hm a b
  let r := anchor m hm
  have hd : DistanceLaw d := star_distance_law m ha (le_trans ha hab)
  have hw : ∀ x, 0 ≤ w x := by
    intro x
    dsimp [w]
    unfold starCharge
    split_ifs
    · exact le_refl 0
    · rcases x with _ | (i | q) <;> simp [radius] <;> linarith
  have hed : ∀ x ∈ starTerminals m, d r x = w x := by
    intro x hx
    by_cases he : x = r
    · subst x
      simp [d, w, r, starDistance, starCharge]
    · cases x with
      | none => simpa using hx
      | some y =>
          change starDistance m a b (anchor m hm) (some y) = starCharge m hm a b (some y)
          rw [starDistance, if_neg (Ne.symm he), starCharge, if_neg he]
          simp [anchor, radius, add_comm]
  have hc : ∀ x ∈ starTerminals m, ∀ y ∈ starTerminals m, x ≠ y → w y ≤ d x y := by
    intro x hx y hy hne
    have hax : a ≤ radius m a b x := by
      rcases x with _ | (i | q)
      · simpa using hx
      · exact le_refl a
      · exact hab
    by_cases he : y = r
    · subst y
      simpa [w, r, starCharge] using hd.nonneg x r
    · cases y with
      | none => simpa using hy
      | some z =>
          dsimp [d, w]
          rw [starCharge, if_neg he, starDistance, if_neg hne]
          simpa [add_comm] using add_le_add_left hax (radius m a b (some z))
  constructor
  · rcases finite_star (d := d) r (starTerminals m) with ⟨t, _, hn, ht⟩
    refine ⟨t, ?_, ?_⟩
    · simpa [r, Finset.insert_eq_of_mem (anchor_mem m hm)] using hn
    · rw [ht, Finset.sum_congr rfl hed]
      exact star_charge_sum m hm a b
  · intro t ht
    have hr : r ∈ t.nodes := by simpa [ht, r] using anchor_mem m hm
    have h := t.cover_charge hd w hw (by simpa [ht] using hc) r hr
    rw [ht] at h
    have hs : (∑ x ∈ starTerminals m, w x) = 2 * (m : ℝ) * a + 2 * b :=
      star_charge_sum m hm a b
    rw [hs] at h
    simpa [w, r, starCharge] using h

/-- Paper Theorem 5(c): an actual star attains the universal lower bound. -/
theorem sharp_star_optimum (m : ℕ) (hm : 0 < m) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IsSteinerOptimum (starDistance m a b) (starTerminals m) ((m : ℝ) * a + 2 * b) := by
  have hd := star_distance_law m ha (le_trans ha hab)
  have hM := sharp_star_mst m hm ha hab
  have hD := sharp_star_diameter m ha hab
  constructor
  · rcases finite_star (d := starDistance m a b) none (starTerminals m) with ⟨t, _, hn, hc⟩
    refine ⟨t, ?_, ?_⟩
    · rw [hn]
      exact Finset.subset_insert _ _
    · rw [hc]
      have he : ∀ x ∈ starTerminals m,
          starDistance m a b none x = radius m a b x := by
        intro x hx
        have hx' : x ≠ none := (mem_starTerminals m x).1 hx
        simp [starDistance, Ne.symm hx', radius]
      rw [Finset.sum_congr rfl he]
      exact radius_sum m a b
  · intro t ht
    have h := mst_diameter_bound hd hM hD t ht
    unfold certificate at h
    linarith

/-- Paper Theorem 6: every feasible positive-diameter triple (k,M,D), k=m+2,
is attained by the extremal pseudometric family. Zero radii are allowed. -/
theorem sharp_parameters (m : ℕ) (hm : 0 < m) (M D : ℝ)
    (hD : 0 ≤ D) (hlo : D ≤ M) (hhi : M ≤ ((m : ℝ) + 1) * D) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧
      IsMST (starDistance m a b) (starTerminals m) M ∧
      IsDiameter (starDistance m a b) (starTerminals m) D ∧
      IsSteinerOptimum (starDistance m a b) (starTerminals m) (certificate M D) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let a : ℝ := (M - D) / (2 * m)
  let b : ℝ := D / 2
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hlo) (by positivity)
  have hab : a ≤ b := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * m)).2
    dsimp [b]
    nlinarith
  have hma : 2 * (m : ℝ) * a = M - D := by
    dsimp [a]
    field_simp [ne_of_gt hm']
    <;> ring
  have hmb : 2 * b = D := by dsimp [b]; ring
  refine ⟨a, b, ha, hab, ?_, ?_, ?_⟩
  · have h := sharp_star_mst m hm ha hab
    convert h using 1 <;> linarith
  · have h := sharp_star_diameter m ha hab
    simpa [hmb] using h
  · have h := sharp_star_optimum m hm ha hab
    convert h using 1
    unfold certificate
    linarith

end MSTCertificates
