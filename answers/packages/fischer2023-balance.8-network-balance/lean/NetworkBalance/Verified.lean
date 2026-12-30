module
public import NetworkBalance.Defs
import all NetworkBalance.Defs
@[expose] public noncomputable section

namespace NetworkBalance

open scoped BigOperators

private theorem attach_length (p : List ℝ) (l : Law) : (attach p l).length = l.length := by
  simp [attach]

private theorem fork_length {d : ℕ} (a b : Shape d) :
    (law (.fork a b)).length = (law a).length + (law b).length := by
  simp [law.eq_2, attach_length]

private theorem gall_length {d a b : ℕ} (sub : Fin (a+b+1) → Shape d) :
    (law (.gall a b sub)).length = ∑ j, (law (sub j)).length := by
  simp [law.eq_3, List.length_flatten, List.map_ofFn, List.sum_ofFn, attach_length, Fin.sum_univ_succ]

/-- Every admissible component tree has the minimum required number of leaf slots. -/
theorem slots_le_leaves (normal : Bool) {d : ℕ} (t : Shape d) (h : admissible normal t) :
    slots normal (galls t) ≤ (law t).length := by
  induction t with
  | leaf => simp [slots, law.eq_1, galls.eq_1]
  | fork a b ia ib =>
    have ha := ia h.1
    have hb := ib h.2
    rw [fork_length, galls.eq_2]
    cases normal <;> simp [slots, exitWeights] at * <;> omega
  | gall a b sub ih =>
    rw [gall_length, galls.eq_3]
    refine le_trans ?_ (Finset.sum_le_sum fun j _ => ih j (h.2.2 j))
    have hsum : (∑ j : Fin (a+b+1), slots normal (galls (sub j))) =
        a+b+1 + ((exitWeights normal).length-1) * ∑ j, galls (sub j) := by
      simp [slots, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum]
    have hn := h.1
    cases normal with
    | false => simp [slots, exitWeights]; omega
    | true =>
      have ⟨ha, hb⟩ := h.2.1 rfl
      simp [slots, exitWeights]
      omega

private def singleBranch {a d : ℕ} (t : Shape d) : Fin (a+1) → Shape d :=
  Fin.cases t fun _ => .leaf

private theorem singleBranch_admissible (normal : Bool) {a d : ℕ} {t : Shape d}
    (h : admissible normal t) (j : Fin (a+1)) :
    admissible normal (singleBranch t j) := by
  cases j using Fin.cases with
  | zero => exact h
  | succ i => simp [singleBranch, admissible.eq_1]

private theorem singleBranch_count {a d : ℕ} (t : Shape d) :
    (∑ j : Fin (a+1), galls (singleBranch t j)) = galls t := by
  rw [Fin.sum_univ_succ]
  simp [singleBranch, galls.eq_1]

private theorem singleBranch_lengths {a d : ℕ} (t : Shape d) :
    (∑ j : Fin (a+1), (law (singleBranch t j)).length) = (law t).length + a := by
  rw [Fin.sum_univ_succ]
  simp [singleBranch, law.eq_1]

private theorem prototype_slots (normal : Bool) (r : ℕ) :
    ∃ (d : ℕ) (t : Shape d), admissible normal t ∧ (law t).length = slots normal r ∧
      galls t = r := by
  induction r with
  | zero => exact ⟨0, .leaf, trivial, by simp [law.eq_1, slots], rfl⟩
  | succ r ih =>
    obtain ⟨d, t, h, hlen, hcount⟩ := ih
    cases normal with
    | false =>
      refine ⟨d+1, .gall 0 1 (singleBranch t), ?_, ?_, ?_⟩
      · exact ⟨by decide, by simp, singleBranch_admissible false h⟩
      · rw [gall_length, singleBranch_lengths, hlen]
        simp [slots, exitWeights]
        omega
      · rw [galls.eq_3, singleBranch_count, hcount]; omega
    | true =>
      refine ⟨d+1, .gall 1 1 (singleBranch t), ?_, ?_, ?_⟩
      · exact ⟨by decide, fun _ => ⟨by decide, by decide⟩, singleBranch_admissible true h⟩
      · rw [gall_length, singleBranch_lengths, hlen]
        simp [slots, exitWeights]
        omega
      · rw [galls.eq_3, singleBranch_count, hcount]; omega

private theorem more_leaves (normal : Bool) (r : ℕ) {d : ℕ} {t : Shape d}
    (h : admissible normal t) (hr : galls t = r) (extra : ℕ) :
    ∃ (e : ℕ) (x : Shape e), admissible normal x ∧
      (law x).length = (law t).length + extra ∧ galls x = r := by
  induction extra with
  | zero => exact ⟨d, t, h, by simp, hr⟩
  | succ extra ih =>
    obtain ⟨e, x, hx, hlen, hcount⟩ := ih
    refine ⟨e+1, .fork x .leaf, ⟨hx, trivial⟩, ?_, ?_⟩
    · rw [fork_length, law.eq_1, hlen]; simp [Nat.add_assoc]
    · simp [galls.eq_2, galls.eq_1, hcount]

/-- The leaf-count condition is sufficient as well as necessary for admissible shapes. -/
theorem feasible (normal : Bool) (n r : ℕ) :
    (∃ (d : ℕ) (t : Shape d), admissible normal t ∧ (law t).length = n ∧ galls t = r) ↔
      slots normal r ≤ n := by
  constructor
  · rintro ⟨d, t, h, hlen, hr⟩
    simpa [hr, hlen] using slots_le_leaves normal t h
  · intro h
    obtain ⟨d, t, ht, hlen, hr⟩ := prototype_slots normal r
    obtain ⟨e, x, hx, hxl, hxr⟩ := more_leaves normal r ht hr (n-slots normal r)
    exact ⟨e, x, hx, by omega, hxr⟩

private theorem bit_mul (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    bit (a*b) = bit a + bit b := by
  rw [bit, Real.log_mul ha hb, add_div, bit, bit]

/-- Scaling a list of route masses separates its internal entropy from its total mass. -/
theorem entropy_scale (c : ℝ) (p : List ℝ) :
    H (p.map (c*·)) = c*H p - c*bit c*p.sum := by
  induction p with
  | nil =>
    simp [H]
  | cons x l ih =>
    simp only [List.map_cons, H, List.sum_cons] at ih ⊢
    rw [ih]
    by_cases hc : c = 0
    · subst c
      ring
    by_cases hx : x = 0
    · subst x
      ring
    rw [bit_mul c x hc hx]
    ring

private theorem entropy_flatten (p : Law) : H p.flatten = (p.map H).sum := by
  induction p with
  | nil => rfl
  | cons xs l ih =>
    simp only [List.flatten_cons, List.map_cons, List.sum_cons, ← ih]
    simp only [H, List.map_append, List.sum_append]

private theorem rowEntropy (p : List ℝ) (hp : p.sum ≠ 0) :
    H p - H [p.sum] = p.sum * H (p.map ((p.sum)⁻¹ * ·)) := by
  have hmap : p.map (fun x => p.sum * (p.sum⁻¹*x)) = p := by
    simp [hp]
  have hnorm : (p.map (p.sum⁻¹*·)).sum = 1 := by
    rw [List.sum_map_mul_left]
    simp [hp]
  have hscale := entropy_scale p.sum (p.map (p.sum⁻¹*·))
  rw [List.map_map] at hscale
  change H (p.map (fun x => p.sum * (p.sum⁻¹*x))) = _ at hscale
  rw [hmap, hnorm, mul_one] at hscale
  rw [hscale]
  simp [H]

/-- Given positive total mass in each group, entropy loss is the mass-weighted within-group entropy. -/
theorem entropy_of_groups (p : Law) (h : ∀ row ∈ p, 0 < row.sum) :
    H p.flatten - H (p.map List.sum) =
      (p.map fun row => row.sum * H (row.map ((row.sum)⁻¹ * ·))).sum := by
  induction p with
  | nil => simp [H]
  | cons row p ih =>
    have hip := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [entropy_flatten] at hip ⊢
    simp only [List.map_cons, List.sum_cons]
    have hrow := rowEntropy row (ne_of_gt (h row (List.mem_cons_self ..)))
    simp only [H, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hrow
    simp only [H, List.map_cons, List.sum_cons] at hip ⊢
    linarith only [hrow, hip]

def threeLeafTree : Shape 2 := .fork .leaf (.fork .leaf .leaf)

def threeExitGall : Shape 1 := .gall 1 1 fun _ => .leaf

private theorem tree_routes :
    law threeLeafTree = [[1/2], [1/4], [1/4]] := by
  norm_num [threeLeafTree, law.eq_1, law.eq_2, attach]

private theorem gall_routes :
    law threeExitGall = [[1/4, 1/4], [1/4], [1/4]] := by
  norm_num [threeExitGall, law.eq_1, law.eq_3, attach, branches, arm, List.ofFn_succ]

private theorem bit_half : bit (1/2 : ℝ) = -1 := by
  rw [bit, one_div, Real.log_inv, neg_div]
  rw [div_self (ne_of_gt (Real.log_pos (by norm_num)))]

private theorem bit_quarter : bit (1/4 : ℝ) = -2 := by
  rw [show (1/4 : ℝ) = (1/2)*(1/2) by norm_num, bit_mul _ _ (by norm_num) (by norm_num),
    bit_half]
  norm_num

/-- A tree and a four-cycle gall have equal endpoint laws and unequal route entropies. -/
theorem equal_endpoints_distinct_entropy :
    (law threeLeafTree).map List.sum = (law threeExitGall).map List.sum ∧
    score threeLeafTree = 0 ∧ score threeExitGall = 1/2 := by
  simp only [score, tree_routes, gall_routes]
  norm_num [H, bit_half, bit_quarter]

end NetworkBalance
