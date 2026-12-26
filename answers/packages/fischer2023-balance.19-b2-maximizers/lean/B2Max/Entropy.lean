module

public import B2Max.Results

public noncomputable section
namespace B2Max

private def logMass (ds : List ℕ) : ℝ :=
  (ds.map (fun a : ℕ => Real.log a / a)).sum

private theorem entropy_from_logMass (t : Tree) : entropy t = logMass (denoms t) / Real.log 2 := by
  unfold entropy
  induction denoms t with
  | nil => simp [logMass]
  | cons a ds ih =>
    simp only [List.map_cons, List.sum_cons, ih, logMass, add_div, div_div]

private def logDeficit (n a : ℕ) : ℝ :=
  ((a : ℝ) / n - 1 - Real.log ((a : ℝ) / n)) / a

private theorem deficit_nonneg {n a : ℕ} (hn : 0 < n) (ha : 0 < a) :
    0 ≤ logDeficit n a := by
  unfold logDeficit
  apply div_nonneg _ (by positivity)
  exact sub_nonneg.mpr (Real.log_le_sub_one_of_pos (by positivity))

private theorem deficit_eq_zero {n a : ℕ} (hn : 0 < n) (ha : 0 < a) :
    logDeficit n a = 0 ↔ a = n := by
  constructor
  · intro hz
    by_contra! hn'
    have hdiv : (a : ℝ) / n ≠ 1 := by
      intro h
      have h' : (a : ℝ) = n := by
        simpa using (div_eq_iff (show (n : ℝ) ≠ 0 by positivity)).mp h
      exact hn' (by exact_mod_cast h')
    have hlt := Real.log_lt_sub_one_of_pos (show 0 < (a : ℝ) / n by positivity) hdiv
    exact (ne_of_gt (div_pos (sub_pos.mpr hlt) (show 0 < (a : ℝ) by positivity))) hz
  · rintro rfl
    simp [logDeficit, show (a : ℝ) ≠ 0 by positivity]

private theorem deficit_sum (n : ℕ) (hn : 0 < n) (ds : List ℕ)
    (positive : ∀ a ∈ ds, 0 < a) :
    (ds.map (logDeficit n)).sum =
      (ds.length : ℝ) / n - probabilityMass ds - logMass ds + Real.log n * probabilityMass ds := by
  induction ds with
  | nil => simp [logMass, probabilityMass]
  | cons a ds ih =>
    have ha := positive a (by simp)
    have haR : (a : ℝ) ≠ 0 := by positivity
    have hnR : (n : ℝ) ≠ 0 := by positivity
    have hpos : ∀ b ∈ ds, 0 < b := fun b hb => positive b (List.mem_cons_of_mem a hb)
    have hx : logDeficit n a = 1/(n:ℝ) - (a:ℝ)⁻¹ - Real.log a / a + Real.log n * (a:ℝ)⁻¹ := by
      unfold logDeficit
      rw [Real.log_div haR hnR]
      field_simp <;> ring
    change logDeficit n a + (ds.map (logDeficit n)).sum =
      ((ds.length+1 : ℕ) : ℝ) / n - ((a:ℝ)⁻¹ + probabilityMass ds) -
        (Real.log a / a + logMass ds) + Real.log n * ((a:ℝ)⁻¹ + probabilityMass ds)
    rw [ih hpos, hx, Nat.cast_add, Nat.cast_one, add_div]
    ring

private theorem normalized_list_entropy (ds : List ℕ) (n : ℕ) (hn : 0 < n)
    (positive : ∀ a ∈ ds, 0 < a) (length : ds.length = n)
    (total : probabilityMass ds = 1) :
    logMass ds ≤ Real.log n ∧ (logMass ds = Real.log n ↔ ∀ a ∈ ds, a = n) := by
  have he := deficit_sum n hn ds positive
  rw [length, total, div_self (show (n:ℝ) ≠ 0 by positivity), sub_self, zero_sub, mul_one] at he
  have hpos : ∀ x ∈ ds.map (logDeficit n), 0 ≤ x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact deficit_nonneg hn (positive a ha)
  have hsum : 0 ≤ (ds.map (logDeficit n)).sum := List.sum_nonneg hpos
  refine ⟨by linarith, ?_⟩
  constructor
  · intro hz a ha
    have hz' : (ds.map (logDeficit n)).sum = 0 := by linarith
    exact (deficit_eq_zero hn (positive a ha)).mp
      (List.all_zero_of_le_zero_le_of_sum_eq_zero hpos hz' (List.mem_map_of_mem ha))
  · intro h
    have hz' : (ds.map (logDeficit n)).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact (deficit_eq_zero hn (positive a ha)).mpr (h a ha)
    linarith

/-- Shannon entropy attains its upper bound exactly at the uniform leaf law. -/
theorem entropy_ceiling (binary : Bool) (t : Tree) (ht : valid binary t) :
    entropy t ≤ Real.log (leaves t) / Real.log 2 ∧
      (entropy t = Real.log (leaves t) / Real.log 2 ↔ ∀ a ∈ denoms t, a = leaves t) := by
  rw [entropy_from_logMass]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hl, he⟩ := normalized_list_entropy (denoms t) (leaves t)
    (valid_leaves_pos binary t ht) (valid_denoms_pos binary t ht) (denom_length t)
    (probability_total binary t ht)
  refine ⟨div_le_div_of_nonneg_right hl hlog.le, ?_⟩
  rw [div_left_inj' hlog.ne']
  exact he


mutual
  theorem uniform_of_same : ∀ t, same t → ∀ a ∈ denoms t, a = leaves t
    | .leaf, _, a, ha => by simpa [denoms, leaves] using ha
    | .node f, hs, a, ha => by
      change a ∈ (denomsF f).map (fun x => f.items.length * x) at ha
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
      obtain ⟨u, hu, hku⟩ := uniform_forest hs.2 k hk
      rw [hku, Nat.mul_comm, hs.1 u hu]
      rfl
  theorem uniform_forest {f : Forest} (hf : sameF f) :
      ∀ a ∈ denomsF f, ∃ u ∈ f.items, a = leaves u := by
    cases f with
    | nil => simp [denomsF]
    | cons t rest =>
      intro a ha
      change a ∈ denoms t ++ denomsF rest at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ⟨t, by simp [Forest.items], uniform_of_same t hf.1 a ha⟩
      · obtain ⟨u, hu, he⟩ := uniform_forest hf.2 a ha
        exact ⟨u, by simp [Forest.items, hu], he⟩
end

private theorem mass_uniform_scaled (ds : List ℕ) (d n : ℕ) (hn : 0 < n)
    (ha : ∀ a ∈ ds, 0 < a) (hh : ∀ a ∈ ds, d * a = n) :
    probabilityMass ds = (ds.length : ℝ) * d / n := by
  induction ds with
  | nil => simp [probabilityMass]
  | cons a ds ih =>
    have ha' := ha a (by simp)
    have hh' : (d : ℝ) * a = n := by exact_mod_cast hh a (by simp)
    have hx : (a : ℝ)⁻¹ = (d : ℝ) / n := by
      apply (eq_div_iff (show (n : ℝ) ≠ 0 by positivity)).mpr
      rw [← hh']
      field_simp <;> ring
    change (a : ℝ)⁻¹ + probabilityMass ds = ((ds.length+1 : ℕ) : ℝ) * d / n
    rw [hx, ih (fun k hk => ha k (List.mem_cons_of_mem a hk))
      (fun k hk => hh k (List.mem_cons_of_mem a hk)), Nat.cast_add, Nat.cast_one]
    ring

private theorem subtree_size_of_uniform (b : Bool) (t : Tree) (ht : valid b t) (d n : ℕ) (hn : 0 < n)
    (hh : ∀ a ∈ denoms t, d * a = n) : leaves t * d = n := by
  have h := mass_uniform_scaled (denoms t) d n hn (valid_denoms_pos b t ht) hh
  rw [probability_total b t ht, denom_length t] at h
  have he := (eq_div_iff (show (n : ℝ) ≠ 0 by positivity)).mp h
  rw [one_mul] at he
  exact_mod_cast he.symm

mutual
  theorem same_of_uniform (b : Bool) : ∀ t, valid b t →
      (∀ a ∈ denoms t, a = leaves t) → same t
    | .leaf, _, _ => trivial
    | .node f, hv, hl => by
      have hd : 0 < f.items.length := lt_of_lt_of_le (by decide) hv.1
      have hn := valid_leaves_pos b (.node f) hv
      exact same_of_uniform_forest b f hv.2.2 f.items.length (leavesF f) hd hn
        (fun a ha => hl _ (List.mem_map_of_mem ha))
  theorem same_of_uniform_forest (b : Bool) :
      ∀ f, validF b f → ∀ d n, 0 < d → 0 < n →
        (∀ a ∈ denomsF f, d * a = n) →
        (∀ u ∈ f.items, leaves u * d = n) ∧ sameF f
    | .nil, _, _, _, _, _, _ => by simp [Forest.items, sameF]
    | .cons t f, hv, d, n, hd, hn, h => by
      have hl : ∀ a ∈ denoms t, d * a = n := fun a ha => h a (List.mem_append_left _ ha)
      have hr : ∀ a ∈ denomsF f, d * a = n := fun a ha => h a (List.mem_append_right _ ha)
      have hs := subtree_size_of_uniform b t hv.1 d n hn hl
      have hsame := same_of_uniform b t hv.1 (fun a ha =>
        Nat.eq_of_mul_eq_mul_left hd ((hl a ha).trans ((Nat.mul_comm d (leaves t)).trans hs).symm))
      obtain ⟨hshape, hsf⟩ := same_of_uniform_forest b f hv.2 d n hd hn hr
      refine ⟨?_, hsame, hsf⟩
      intro u hu
      change u ∈ t :: f.items at hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hs
      · exact hshape u hu
end

private theorem star_children (n : ℕ) :
    validF false (Forest.stars n) ∧ leavesF (Forest.stars n) = n ∧
      (Forest.stars n).items.length = n ∧ (∀ t ∈ (Forest.stars n).items, t = .leaf) ∧
      sameF (Forest.stars n) := by
  induction n with
  | zero => simp [Forest.stars, validF, leavesF, Forest.items, sameF]
  | succ n ih =>
    obtain ⟨hv, hl, hi, hu, hsame⟩ := ih
    simp [Forest.stars, validF, leavesF, Forest.items, sameF, valid, leaves, same, hv, hl, hi,
      hsame, Nat.add_comm]
    exact hu

private theorem uniform_witness (n : ℕ) (hn : 0 < n) :
    ∃ t, valid false t ∧ leaves t = n ∧ same t := by
  by_cases h : n = 1
  · subst n
    exact ⟨.leaf, trivial, rfl, trivial⟩
  · obtain ⟨hv, hl, hi, hu, hsame⟩ := star_children n
    refine ⟨.node (Forest.stars n), ?_, hl, ?_⟩
    · change 2 ≤ (Forest.stars n).items.length ∧ (false = true → _) ∧ _
      exact ⟨by omega, fun he => Bool.noConfusion he, hv⟩
    · refine ⟨?_, hsame⟩
      intro t ht
      rw [hu t ht, leaves, one_mul, hi, hl]

/-- Equality in the entropy bound identifies exactly the unit-leaf same-trees. -/
theorem maximum_iff_same {t : Tree} (ht : valid false t) :
    IsMax false (leaves t) t ↔ same t := by
  constructor
  · intro hm
    obtain ⟨u, hv, hl, hs⟩ := uniform_witness (leaves t) (valid_leaves_pos false t ht)
    have he := (entropy_ceiling false u hv).2.mpr (uniform_of_same u hs)
    rw [hl] at he
    have hlo := hm.2.2 u hv hl
    rw [he] at hlo
    have eq := le_antisymm (entropy_ceiling false t ht).1 hlo
    exact same_of_uniform false t ht ((entropy_ceiling false t ht).2.mp eq)
  · intro hs
    refine ⟨ht, rfl, ?_⟩
    intro u hv hl
    have h := (entropy_ceiling false u hv).1
    rw [hl, ← (entropy_ceiling false t ht).2.mpr (uniform_of_same t hs)] at h
    exact h

end B2Max
