module

public import B2Max.Defs

public noncomputable section
namespace B2Max

mutual
  theorem valid_leaves_pos (b : Bool) : ∀ t, valid b t → 0 < leaves t
    | .leaf, _ => by simp [leaves]
    | .node f, h => by
      have hs := valid_forest_leaves b f h.2.2
      change 0 < leavesF f
      linarith [h.1]
  theorem valid_forest_leaves (b : Bool) : ∀ f, validF b f → f.items.length ≤ leavesF f
    | .nil, _ => by simp [Forest.items, leavesF]
    | .cons t f, h => by
      have ht := valid_leaves_pos b t h.1
      have hf := valid_forest_leaves b f h.2
      simp only [Forest.items, List.length_cons, leavesF]
      omega
end

mutual
  theorem denom_length : ∀ t, (denoms t).length = leaves t
    | .leaf => rfl
    | .node f => by simp [denoms, leaves, denom_length_forest f]
  theorem denom_length_forest : ∀ f, (denomsF f).length = leavesF f
    | .nil => rfl
    | .cons t f => by simp [denomsF, leavesF, denom_length t, denom_length_forest f]
end

mutual
  theorem valid_denoms_pos (b : Bool) : ∀ t, valid b t → ∀ a ∈ denoms t, 0 < a
    | .leaf, _, a, hm => by simp [denoms] at hm; omega
    | .node f, hv, a, hm => by
      change a ∈ (denomsF f).map (fun x => f.items.length * x) at hm
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
      have hd : 0 < f.items.length := lt_of_lt_of_le (by decide) hv.1
      exact Nat.mul_pos hd (valid_denoms_pos_forest b f hv.2.2 k hk)
  theorem valid_denoms_pos_forest (b : Bool) : ∀ f, validF b f → ∀ a ∈ denomsF f, 0 < a
    | .nil, _, a, hm => by simp [denomsF] at hm
    | .cons t f, hv, a, hm => by
      change a ∈ denoms t ++ denomsF f at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact valid_denoms_pos b t hv.1 a hm
      · exact valid_denoms_pos_forest b f hv.2 a hm
end

private theorem mass_append (xs ys : List ℕ) :
    probabilityMass (xs ++ ys) = probabilityMass xs + probabilityMass ys := by
  simp [probabilityMass]

private theorem mass_scale (d : ℕ) (ds : List ℕ) :
    probabilityMass (ds.map (fun a => d * a)) = probabilityMass ds / d := by
  induction ds with
  | nil => simp [probabilityMass]
  | cons a ds ih =>
    change ((d*a : ℕ) : ℝ)⁻¹ + probabilityMass (ds.map (fun a => d * a)) =
      ((a : ℝ)⁻¹ + probabilityMass ds) / d
    rw [ih, Nat.cast_mul, mul_inv_rev, add_div]
    rfl

mutual
  /-- The reciprocal degree products are the weights of a normalized law. -/
  theorem probability_total (b : Bool) : ∀ t, valid b t → probabilityMass (denoms t) = 1
    | .leaf, _ => by simp [denoms, probabilityMass]
    | .node f, hv => by
      change probabilityMass ((denomsF f).map (fun u => f.items.length * u)) = 1
      rw [mass_scale, probability_total_forest b f hv.2.2]
      have hd : 0 < f.items.length := lt_of_lt_of_le (by decide) hv.1
      exact div_self (by exact_mod_cast hd.ne')
  theorem probability_total_forest (b : Bool) :
      ∀ f, validF b f → probabilityMass (denomsF f) = f.items.length
    | .nil, _ => by simp [denomsF, Forest.items, probabilityMass]
    | .cons t f, hv => by
      simp only [denomsF, mass_append, probability_total b t hv.1,
        probability_total_forest b f hv.2, Forest.items, List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
end

private theorem valid_one_leaf (b : Bool) (t : Tree) (ht : valid b t)
    (hl : leaves t = 1) : t = .leaf := by
  cases t with
  | leaf => rfl
  | node f =>
    have hw := valid_forest_leaves b f ht.2.2
    have hd := ht.1
    change leavesF f = 1 at hl
    omega

private theorem leaf_ismax (b : Bool) : IsMax b 1 .leaf := by
  refine ⟨trivial, rfl, ?_⟩
  intro t ht hl
  rw [valid_one_leaf b t ht hl]

theorem count_one (binary : Bool) : count binary 1 = 1 := by
  have he : maxCodes binary 1 = {0} := by
    ext c
    change (∃ t, IsMax binary 1 t ∧ code t = c) ↔ c = 0
    constructor
    · rintro ⟨t, ht, hc⟩
      rw [valid_one_leaf binary t ht.1 ht.2.1] at hc
      exact hc.symm
    · rintro rfl
      exact ⟨.leaf, leaf_ismax binary, rfl⟩
  simp [count, he]

theorem height_one (H : ℕ) : countLE 1 H = 1 := by
  unfold countLE
  have he : ({c : ℕ | ∃ t, IsMax false 1 t ∧ code t = c ∧ height t ≤ H} : Set ℕ) = {0} := by
    ext c
    change (∃ t, IsMax false 1 t ∧ code t = c ∧ height t ≤ H) ↔ c = 0
    constructor
    · rintro ⟨t, ht, hc, _⟩
      rw [valid_one_leaf false t ht.1 ht.2.1] at hc
      exact hc.symm
    · rintro rfl
      exact ⟨.leaf, leaf_ismax false, rfl, Nat.zero_le _⟩
  rw [he]
  simp

theorem height_zero (n : ℕ) (hn : 1 < n) : countLE n 0 = 0 := by
  have he : ({c : ℕ | ∃ t, IsMax false n t ∧ code t = c ∧ height t ≤ 0} : Set ℕ) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro c ⟨t, ht, hc, hh⟩
    cases t with
    | leaf => exact hn.ne ht.2.1
    | node f => simp [height] at hh
  rw [countLE, he]
  simp

end B2Max
