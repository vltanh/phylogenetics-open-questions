module

public import SafeAgglomeration.Defs

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace SafeAgglomeration

private def errors {n : ℕ} (D T : Matrix n) (R : Finset (Fin n)) : Set ℝ :=
  {r | ∃ a ∈ R, ∃ b ∈ R, r = |D a b - T a b|}

private theorem errors_finite {n : ℕ} (D T : Matrix n) (R : Finset (Fin n)) :
    (errors D T R).Finite := by
  refine (Set.finite_range fun p : Fin n × Fin n => |D p.1 p.2 - T p.1 p.2|).subset ?_
  rintro x ⟨a, _, b, _, rfl⟩
  exact ⟨(a, b), rfl⟩

private theorem error_le_distance {n : ℕ} (D T : Matrix n) (R : Finset (Fin n))
    (a b : Fin n) (ha : a ∈ R) (hb : b ∈ R) :
    |D a b - T a b| ≤ distance D T R :=
  le_csSup (errors_finite D T R).bddAbove ⟨a, ha, b, hb, rfl⟩

private theorem distance_nonneg {n : ℕ} (D T : Matrix n) (R : Finset (Fin n)) :
    0 ≤ distance D T R := by
  by_cases h : R.Nonempty
  · obtain ⟨a, ha⟩ := h
    exact (abs_nonneg _).trans (error_le_distance D T R a a ha ha)
  · have : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [distance, this]

private theorem distance_le {n : ℕ} (D T : Matrix n) (R : Finset (Fin n)) (x : ℝ)
    (hx : 0 ≤ x) (bound : ∀ a ∈ R, ∀ b ∈ R, |D a b - T a b| ≤ x) :
    distance D T R ≤ x := by
  by_cases h : R.Nonempty
  · obtain ⟨a, ha⟩ := h
    apply csSup_le (s := errors D T R) ⟨_, a, ha, a, ha, rfl⟩
    rintro r ⟨i, hi, j, hj, rfl⟩
    exact bound i hi j hj
  · have : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simpa [distance, this] using hx

private theorem zero_additive {n : ℕ} (R : Finset (Fin n)) : Additive (0 : Matrix n) R := by
  simp [Additive, gap]

private theorem rho_le {n : ℕ} (D T : Matrix n) (R : Finset (Fin n)) (h : Additive T R) :
    rho D R ≤ distance D T R := by
  let fits : Set ℝ := {r | ∃ V : Matrix n, Additive V R ∧ r = distance D V R}
  have aboveZero : BddBelow fits := ⟨0, by rintro r ⟨V, _, rfl⟩; exact distance_nonneg D V R⟩
  exact csInf_le aboveZero ⟨T, h, rfl⟩

private theorem le_rho {n : ℕ} (D : Matrix n) (R : Finset (Fin n)) (x : ℝ)
    (h : ∀ T, Additive T R → x ≤ distance D T R) : x ≤ rho D R := by
  unfold rho
  apply le_csInf
  · exact ⟨_, 0, zero_additive R, rfl⟩
  · rintro r ⟨T, hT, rfl⟩
    exact h T hT

private theorem restriction_additive {n : ℕ} (T : Matrix n) (R S : Finset (Fin n))
    (f : Fin n → Fin n) (h : Additive T R) (maps : ∀ i ∈ S, f i ∈ R)
    (injective : Set.InjOn f (↑S : Set (Fin n))) : Additive (fun i j => T (f i) (f j)) S := by
  refine ⟨fun i hi => h.1 _ (maps i hi), fun i hi j hj => h.2.1 _ (maps i hi) _ (maps j hj),
    fun i hi j hj k hk => h.2.2.1 _ (maps i hi) _ (maps j hj) _ (maps k hk), ?_⟩
  rintro i hi j hj k hk l hl ⟨hij, hik, hil, hjk, hjl, hkl⟩
  exact h.2.2.2 _ (maps i hi) _ (maps j hj) _ (maps k hk) _ (maps l hl)
    ⟨fun e => hij (injective hi hj e), fun e => hik (injective hi hk e),
      fun e => hil (injective hi hl e), fun e => hjk (injective hj hk e),
      fun e => hjl (injective hj hl e), fun e => hkl (injective hk hl e)⟩

theorem quartet_lower_bound {n : ℕ} (D : Matrix n) (R : Finset (Fin n))
    (a b c d : Fin n) (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hd : d ∈ R)
    (distinct : DifferentFour a b c d) :
    gap D a b c d / 4 ≤ rho D R := by
  apply le_rho
  intro T hT
  let e := distance D T R
  have err (x y : Fin n) (hx : x ∈ R) (hy : y ∈ R) :
      -(e) ≤ D x y - T x y ∧ D x y - T x y ≤ e :=
    abs_le.mp (error_le_distance D T R x y hx hy)
  have h := hT.2.2.2 a ha b hb c hc d hd distinct
  unfold gap at h ⊢
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  have hx : T a b + T c d ≤ max (T a c + T b d) (T a d + T b c) := sub_nonpos.mp h
  rcases le_max_iff.mp hx with hleft | hright
  · linarith [(err a b ha hb).2, (err c d hc hd).2, (err a c ha hc).1,
      (err b d hb hd).1, le_max_left (D a c + D b d) (D a d + D b c)]
  · linarith [(err a b ha hb).2, (err c d hc hd).2, (err a d ha hd).1,
      (err b c hb hc).1, le_max_right (D a c + D b d) (D a d + D b c)]

private noncomputable def groupMetric {G : Type*} [DecidableEq G] (arm : G → ℝ) (x y : G) : ℝ :=
  if x = y then 0 else arm x + arm y

private noncomputable def groupedTree {G : Type*} [DecidableEq G] {n : ℕ}
    (label : Fin n → G) (pendant : Fin n → ℝ) (arm : G → ℝ) : Matrix n :=
  fun i j => if i = j then 0 else pendant i + pendant j + groupMetric arm (label i) (label j)

set_option maxHeartbeats 1500000 in
private theorem groupedTree_additive {G : Type*} [DecidableEq G] {n : ℕ}
    (label : Fin n → G) (pendant : Fin n → ℝ) (arm : G → ℝ) (R : Finset (Fin n))
    (ple : ∀ i, 0 ≤ pendant i) (ale : ∀ i, 0 ≤ arm i) :
    Additive (groupedTree label pendant arm) R := by
  have gnonnegative (i j : G) : 0 ≤ groupMetric arm i j := by
    by_cases h : i = j <;> simp [groupMetric, h, add_nonneg (ale i) (ale j)]
  have gsymm (i j : G) : groupMetric arm i j = groupMetric arm j i := by
    simp [groupMetric, eq_comm, add_comm]
  have gtriangle (i j k : G) :
      groupMetric arm i j ≤ groupMetric arm i k + groupMetric arm k j := by
    by_cases x : i = j <;> by_cases y : i = k <;> by_cases z : k = j <;>
      simp_all [groupMetric] <;> linarith [ale i, ale j, ale k]
  have gfour (i j k l : G) :
      groupMetric arm i j + groupMetric arm k l ≤
        max (groupMetric arm i k + groupMetric arm j l)
            (groupMetric arm i l + groupMetric arm j k) := by
    apply le_max_iff.mpr
    by_cases ij : i = j <;> by_cases ik : i = k <;> by_cases il : i = l <;>
      by_cases jk : j = k <;> by_cases jl : j = l <;> by_cases kl : k = l <;>
      simp_all only [groupMetric, ite_true, ite_false] <;>
      first
      | left; linarith [ale i, ale j, ale k, ale l]
      | right; linarith [ale i, ale j, ale k, ale l]
  refine ⟨fun i _ => by simp [groupedTree], ?_, ?_, ?_⟩
  · intro i _ j _
    by_cases h : i = j
    · subst j
      simp [groupedTree]
    · simp only [groupedTree, h, Ne.symm h, ite_false]
      exact ⟨add_nonneg (add_nonneg (ple i) (ple j)) (gnonnegative _ _), by rw [gsymm]; ring⟩
  · intro i _ j _ k _
    by_cases ij : i = j <;> by_cases ik : i = k <;> by_cases kj : k = j <;>
      simp_all only [groupedTree, ite_true, ite_false] <;>
      linarith [gtriangle (label i) (label j) (label k), ple i, ple j, ple k,
        gnonnegative (label i) (label k), gnonnegative (label k) (label j),
        gnonnegative (label j) (label k)]
  · rintro i _ j _ k _ l _ ⟨ij, ik, il, jk, jl, kl⟩
    apply sub_nonpos.mpr
    apply le_max_iff.mpr
    rcases le_max_iff.mp (gfour (label i) (label j) (label k) (label l)) with h | h
    · left
      simp only [groupedTree, ij, ik, jl, kl, ite_false]
      linarith
    · right
      simp only [groupedTree, ij, il, jk, kl, ite_false]
      linarith

private def baseGroup (i : Fin 9) : Fin 3 :=
  if i = 0 ∨ i = 2 then 0 else if i.val < 4 then 1 else 2

private noncomputable def basePendant (i : Fin 9) : ℝ := if i.val < 4 then 4 else 1 / 100
private noncomputable def baseArm (i : Fin 3) : ℝ := if i = 2 then 17 / 4 else 3 / 2

private noncomputable def baseFit : Matrix 9 := groupedTree baseGroup basePendant baseArm

private def integerWitness (a b : Fin 9) : ℤ :=
  let i := min a.val b.val
  let j := max a.val b.val
  if i = j then 0 else
  if j < 4 then
    if i = 0 ∧ j = 1 then 600 else
    if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 450 else 500
  else if i < 4 then (if i < 2 then 438 else 538)
  else 1

private theorem integerWitness_eq (a b : Fin 9) : witness a b * 50 = (integerWitness a b : ℝ) := by
  fin_cases a <;> fin_cases b <;>
    norm_num [witness, integerWitness, min_def, max_def, Fin.ext_iff]

private def integerQ (a b : Fin 9) : ℤ :=
  7 * integerWitness a b - (∑ k : Fin 9, integerWitness a k) - (∑ k : Fin 9, integerWitness b k)

private theorem integerQ_eq (a b : Fin 9) : q witness Finset.univ a b * 50 = (integerQ a b : ℝ) := by
  unfold q integerQ
  simp only [Finset.card_univ, Fintype.card_fin]
  push_cast
  simp only [sub_mul, Finset.sum_mul, integerWitness_eq]
  norm_num
  linear_combination 7 * integerWitness_eq a b

private theorem integerQ_min :
    ∀ a b : Fin 9, a ≠ b → (a, b) ≠ (2, 3) → (a, b) ≠ (3, 2) →
      integerQ 2 3 < integerQ a b := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem witness_initial_radius :
    rho witness Finset.univ = 1 ∧
    (∀ a b : Fin 9, a ≠ b → (a, b) ≠ (2, 3) → (a, b) ≠ (3, 2) →
      q witness Finset.univ 2 3 < q witness Finset.univ a b) := by
  have fit : Additive baseFit Finset.univ := by
    apply groupedTree_additive
    · intro i
      unfold basePendant
      split <;> norm_num
    · intro i
      unfold baseArm
      split <;> norm_num
  refine ⟨le_antisymm ((rho_le witness baseFit Finset.univ fit).trans ?_) ?_, ?_⟩
  · apply distance_le _ _ _ 1 (by norm_num)
    intro i _ j _
    fin_cases i <;> fin_cases j <;>
      norm_num [baseFit, groupedTree, baseGroup, basePendant, baseArm, groupMetric, witness,
        Fin.ext_iff, min_def, max_def, abs_le]
  · have h := quartet_lower_bound witness Finset.univ 0 1 2 4
      (by simp) (by simp) (by simp) (by simp) (by unfold DifferentFour; decide : DifferentFour 0 1 2 (4 : Fin 9))
    norm_num [gap, witness, Fin.ext_iff, min_def, max_def] at h
    exact h
  · intro a b distinct not23 not32
    apply (mul_lt_mul_iff_of_pos_right (by norm_num : (0 : ℝ) < 50)).mp
    rw [integerQ_eq, integerQ_eq]
    exact_mod_cast integerQ_min a b distinct not23 not32

theorem witness_shift_lower (lambda shift : ℝ) (_h : 0 ≤ lambda ∧ lambda ≤ 1) :
    1 + min lambda (1 - lambda) / 4 ≤
      rho (reduce witness 2 3 lambda shift) (Finset.univ.erase 3) := by
  have h := quartet_lower_bound (reduce witness 2 3 lambda shift) (Finset.univ.erase 3) 0 1 2 4
    (by decide) (by decide) (by decide) (by decide) (by unfold DifferentFour; decide)
  have quartet :
      gap (reduce witness 2 3 lambda shift) 0 1 2 4 =
        4 + min lambda (1 - lambda) := by
    norm_num [gap, reduce, witness, min_def, max_def, Fin.ext_iff]
    split <;> split <;> linarith
  rw [quartet] at h
  linarith

private def fitGroup (i : Fin 9) : Fin 3 :=
  if i = 1 ∨ i = 2 then 0 else if i = 0 then 1 else 2

private noncomputable def fitPendant (w : ℝ) (i : Fin 9) : ℝ :=
  if i = 1 then (11 + 2 * w - 2 * (1 + w / 4)) / 2 else
  if i = 2 then (7 + 2 * (1 + w / 4)) / 2 else
  if i = 0 then 6 - (1 + w / 4) else 1 / 100

private noncomputable def fitArm (w : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then (5 - w - 2 * (1 + w / 4)) / 2 else
  if i = 1 then 0 else 244 / 25 - 7 + (1 + w / 4) - 1 / 100

private noncomputable def fitLow (w : ℝ) : Matrix 9 :=
  groupedTree fitGroup (fitPendant w) (fitArm w)

private theorem fitLow_additive (w : ℝ) (h0 : 0 ≤ w) (hhalf : w ≤ 1 / 2) :
    Additive (fitLow w) (Finset.univ.erase 3) := by
  apply groupedTree_additive
  · intro i
    unfold fitPendant
    split
    · linarith
    · split
      · linarith
      · split <;> linarith
  · intro i
    unfold fitArm
    split
    · linarith
    · split <;> linarith

set_option maxHeartbeats 1500000 in
private theorem fitLow_approx (w : ℝ) (h0 : 0 ≤ w) (_hhalf : w ≤ 1 / 2)
    (i j : Fin 9) (hi : i ∈ Finset.univ.erase (3 : Fin 9)) (hj : j ∈ Finset.univ.erase (3 : Fin 9)) :
    |reduce witness 2 3 w 0 i j - fitLow w i j| ≤ 1 + w / 4 := by
  fin_cases i <;> fin_cases j <;> norm_num [Finset.mem_erase] at hi <;> norm_num [Finset.mem_erase] at hj
  all_goals simp only [abs_le]
  all_goals
    norm_num [fitLow, groupedTree, fitGroup, groupMetric, fitPendant, fitArm,
      reduce, witness, min_def, max_def, Fin.ext_iff]
  all_goals constructor <;> linarith

private def flip (i : Fin 9) : Fin 9 := Equiv.swap 0 1 i

private theorem flip_memory (i : Fin 9) (hi : i ∈ Finset.univ.erase (3 : Fin 9)) :
    flip i ∈ Finset.univ.erase (3 : Fin 9) := by
  fin_cases i <;> simp_all [flip, Equiv.swap_apply_def]

set_option maxHeartbeats 1500000 in
private theorem flip_reduce (w : ℝ) (i j : Fin 9)
    (hi : i ∈ Finset.univ.erase (3 : Fin 9)) (hj : j ∈ Finset.univ.erase (3 : Fin 9)) :
    reduce witness 2 3 w 0 i j = reduce witness 2 3 (1 - w) 0 (flip i) (flip j) := by
  fin_cases i <;> fin_cases j <;> norm_num [Finset.mem_erase] at hi <;> norm_num [Finset.mem_erase] at hj
  all_goals norm_num [flip, Equiv.swap_apply_def, reduce, witness, min_def, max_def, Fin.ext_iff, add_comm]

theorem witness_sharp_reduction (lambda : ℝ) (h : 0 ≤ lambda ∧ lambda ≤ 1) :
    rho (reduce witness 2 3 lambda 0) (Finset.univ.erase 3) =
      1 + min lambda (1 - lambda) / 4 := by
  apply le_antisymm _ (witness_shift_lower lambda 0 h)
  by_cases hhalf : lambda ≤ 1 / 2
  · rw [min_eq_left (by linarith : lambda ≤ 1 - lambda)]
    exact (rho_le _ _ _ (fitLow_additive lambda h.1 hhalf)).trans
      (distance_le _ _ _ _ (by linarith [h.1]) (fun i hi j hj => fitLow_approx lambda h.1 hhalf i j hi hj))
  · have hw0 : 0 ≤ 1 - lambda := by linarith [h.2]
    have hwhalf : 1 - lambda ≤ 1 / 2 := by linarith
    rw [min_eq_right (by linarith : 1 - lambda ≤ lambda)]
    let T : Matrix 9 := fun i j => fitLow (1 - lambda) (flip i) (flip j)
    have hT : Additive T (Finset.univ.erase (3 : Fin 9)) :=
      restriction_additive _ _ _ flip (fitLow_additive _ hw0 hwhalf) flip_memory
        (Equiv.swap (0 : Fin 9) 1).injective.injOn
    refine (rho_le _ _ _ hT).trans (distance_le _ _ _ _ (by linarith) ?_)
    intro i hi j hj
    rw [flip_reduce lambda i j hi hj]
    exact fitLow_approx _ hw0 hwhalf _ _ (flip_memory i hi) (flip_memory j hj)

private def representative {n : ℕ} (a keep i : Fin n) : Fin n :=
  if i = a then keep else i

@[simp] private theorem representative_self {n : ℕ} (a i : Fin n) :
    representative a a i = i := by
  unfold representative
  split
  · exact (show i = a from by assumption).symm
  · rfl

private theorem representative_mem {n : ℕ} (R : Finset (Fin n)) (a b keep : Fin n)
    (keepR : keep ∈ R) (i : Fin n) (hi : i ∈ R.erase b) :
    representative a keep i ∈ R := by
  by_cases h : i = a
  · simpa [representative, h] using keepR
  · simpa [representative, h] using (Finset.mem_erase.mp hi).2

private theorem representative_injective {n : ℕ} (R : Finset (Fin n)) (a b keep : Fin n)
    (hkeep : keep = a ∨ keep = b) :
    Set.InjOn (representative a keep) (↑(R.erase b) : Set (Fin n)) := by
  rintro i hi j hj equal
  rcases hkeep with rfl | rfl
  · simpa using equal
  have hi' := (Finset.mem_erase.mp hi).1
  have hj' := (Finset.mem_erase.mp hj).1
  by_cases ha : i = a <;> by_cases hb : j = a <;>
    simp_all [representative, eq_comm]

private theorem reduce_as_mix {n : ℕ} (T : Matrix n) (R : Finset (Fin n)) (a b : Fin n)
    (hT : ∀ i ∈ R, ∀ j ∈ R, T i j = T j i) (diag : ∀ i ∈ R, T i i = 0)
    (aR : a ∈ R) (bR : b ∈ R) (lambda : ℝ) (i j : Fin n)
    (hi : i ∈ R.erase b) (hj : j ∈ R.erase b) :
    reduce T a b lambda 0 i j =
      lambda * T i j + (1 - lambda) * T (representative a b i) (representative a b j) := by
  have hir := (Finset.mem_erase.mp hi).2
  have hjr := (Finset.mem_erase.mp hj).2
  by_cases eq : i = j
  · subst j
    simp [reduce, diag i hir, diag _ (representative_mem R a b b bR i hi)]
  · by_cases x : i = a
    · have y : j ≠ a := fun h => eq (x.trans h.symm)
      simp [reduce, representative, x, y, Ne.symm y]
    · by_cases y : j = a
      · subst j
        simp [reduce, representative, eq, hT a aR i hir, hT b bR i hir]
      · simp [reduce, representative, eq, x, y]
        ring

theorem endpoint_nonexpansive {n : ℕ} (D : Matrix n) (R : Finset (Fin n))
    (symm : ∀ a b, D a b = D b a) (diag : ∀ a, D a a = 0)
    (a b : Fin n) (aR : a ∈ R) (bR : b ∈ R) (_ab : a ≠ b)
    (lambda : ℝ) (endp : lambda = 0 ∨ lambda = 1) :
    rho (reduce D a b lambda 0) (R.erase b) ≤ rho D R := by
  apply le_rho
  intro T hT
  let keep := if lambda = 0 then b else a
  let f := representative a keep
  have keepR : keep ∈ R := by
    dsimp [keep]
    split <;> assumption
  have maps (i : Fin n) (hi : i ∈ R.erase b) : f i ∈ R :=
    representative_mem R a b keep keepR i hi
  have inj : Set.InjOn f (↑(R.erase b) : Set (Fin n)) := by
    apply representative_injective R a b
    dsimp [keep]
    split <;> simp
  have fit : Additive (fun i j => T (f i) (f j)) (R.erase b) :=
    restriction_additive T R (R.erase b) f hT maps inj
  apply (rho_le _ _ _ fit).trans
  apply distance_le _ _ _ _ (distance_nonneg D T R)
  intro i hi j hj
  rw [reduce_as_mix D R a b (fun i _ j _ => symm i j) (fun i _ => diag i) aR bR lambda i j hi hj]
  rcases endp with rfl | rfl
  · simpa [keep, f] using error_le_distance D T R _ _ (maps i hi) (maps j hj)
  · have hiR := (Finset.mem_erase.mp hi).2
    have hjR := (Finset.mem_erase.mp hj).2
    simpa [keep, f] using
      error_le_distance D T R i j hiR hjR

theorem reference_collapse {n : ℕ} (G : Matrix n) (R : Finset (Fin n))
    (add : Additive G R) (a b : Fin n) (aR : a ∈ R) (bR : b ∈ R) (_ab : a ≠ b)
    (constant : ConstantDifference G R a b)
    (lambda : ℝ) (weight : 0 ≤ lambda ∧ lambda ≤ 1) :
    Additive (reduce G a b lambda 0) (R.erase b) := by
  let f := representative a b
  have maps (i : Fin n) (hi : i ∈ R.erase b) : f i ∈ R :=
    representative_mem R a b b bR i hi
  have hs (i : Fin n) (hi : i ∈ R.erase b) : i ∈ R := (Finset.mem_erase.mp hi).2
  have mix (i j : Fin n) (hi : i ∈ R.erase b) (hj : j ∈ R.erase b) :
      reduce G a b lambda 0 i j = lambda * G i j + (1 - lambda) * G (f i) (f j) :=
    reduce_as_mix G R a b (fun i hi j hj => (add.2.1 i hi j hj).2)
      add.1 aR bR lambda i j hi hj
  have unchanged : ∀ i ∈ R.erase b, ∀ j ∈ R.erase b, i ≠ j →
      G i j - G (f i) (f j) = if i = a ∨ j = a then constant.choose else 0 := by
    intro i hi j hj ij
    have outside (x : Fin n) (hx : x ∈ R.erase b) (hne : x ≠ a) :
        x ∈ (R.erase a).erase b := by
      simp only [Finset.mem_erase] at hx ⊢
      exact ⟨hx.1, hne, hx.2⟩
    by_cases ai : i = a
    · subst i
      have aj : j ≠ a := Ne.symm ij
      simpa [f, representative, aj] using constant.choose_spec j (outside j hj aj)
    · by_cases aj : j = a
      · subst j
        have ga := (add.2.1 i (hs i hi) a aR).2
        have gb := (add.2.1 (f i) (maps i hi) b bR).2
        simpa [f, representative, ai, ga] using (show G i a - G (f i) b = constant.choose from
          by rw [ga, gb]; simpa [f, representative, ai] using constant.choose_spec i (outside i hi ai))
      · simp [f, representative, ai, aj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    simp [reduce]
  · intro i hi j hj
    rw [mix i j hi hj, mix j i hj hi]
    refine ⟨add_nonneg (mul_nonneg weight.1 (add.2.1 i (hs i hi) j (hs j hj)).1)
      (mul_nonneg (sub_nonneg.mpr weight.2) (add.2.1 _ (maps i hi) _ (maps j hj)).1), ?_⟩
    rw [(add.2.1 i (hs i hi) j (hs j hj)).2, (add.2.1 _ (maps i hi) _ (maps j hj)).2]
  · intro i hi j hj k hk
    rw [mix i j hi hj, mix i k hi hk, mix k j hk hj]
    have first := mul_le_mul_of_nonneg_left (add.2.2.1 i (hs i hi) j (hs j hj) k (hs k hk)) weight.1
    have last := mul_le_mul_of_nonneg_left (add.2.2.1 _ (maps i hi) _ (maps j hj) _ (maps k hk))
      (sub_nonneg.mpr weight.2)
    linarith only [first, last]
  · rintro i hi j hj k hk l hl ⟨ij, ik, il, jk, jl, kl⟩
    have hG := add.2.2.2 i (hs i hi) j (hs j hj) k (hs k hk) l (hs l hl)
      ⟨ij, ik, il, jk, jl, kl⟩
    have shift (x y : Fin n) (hx : x ∈ R.erase b) (hy : y ∈ R.erase b) (hne : x ≠ y) :
        reduce G a b lambda 0 x y =
          G x y - (1 - lambda) * (if x = a ∨ y = a then constant.choose else 0) := by
      rw [mix x y hx hy]
      have u := unchanged x hx y hy hne
      linear_combination -(1 - lambda) * u
    have eqPair :
        (if i = a ∨ j = a then constant.choose else 0) +
          (if k = a ∨ l = a then constant.choose else 0) =
        (if i = a ∨ k = a then constant.choose else 0) +
          (if j = a ∨ l = a then constant.choose else 0) ∧
        (if i = a ∨ j = a then constant.choose else 0) +
          (if k = a ∨ l = a then constant.choose else 0) =
        (if i = a ∨ l = a then constant.choose else 0) +
          (if j = a ∨ k = a then constant.choose else 0) := by
      by_cases h1 : i = a <;> by_cases h2 : j = a <;> by_cases h3 : k = a <;>
        by_cases h4 : l = a <;> simp_all
    unfold gap at hG ⊢
    rw [shift i j hi hj ij, shift k l hk hl kl, shift i k hi hk ik,
      shift j l hj hl jl, shift i l hi hl il, shift j k hj hk jk]
    apply sub_nonpos.mpr
    rcases le_max_iff.mp (sub_nonpos.mp hG) with hleft | hright
    · apply (show _ ≤ _ from ?_).trans (le_max_left _ _)
      linarith only [hleft, congrArg (fun x => (1-lambda)*x) eqPair.1]
    · apply (show _ ≤ _ from ?_).trans (le_max_right _ _)
      linarith only [hright, congrArg (fun x => (1-lambda)*x) eqPair.2]

theorem certified_nonexpansive {n : ℕ} (D G : Matrix n) (R : Finset (Fin n))
    (add : Additive G R) (a b : Fin n) (aR : a ∈ R) (bR : b ∈ R) (ab : a ≠ b)
    (constant : ConstantDifference G R a b)
    (bound lambda : ℝ) (lower : bound ≤ rho D R)
    (cert : IntervalCertificate D G R a b bound lambda) :
    rho (reduce D a b lambda 0) (R.erase b) ≤ rho D R := by
  apply (rho_le _ _ _ (reference_collapse G R add a b aR bR ab constant lambda ⟨cert.1, cert.2.1⟩)).trans
  have hr : 0 ≤ rho D R := le_rho D R 0 (fun T _ => distance_nonneg D T R)
  apply (distance_le _ _ _ (max 0 bound) (le_max_left 0 bound) ?_).trans (max_le hr lower)
  intro i hi j hj
  have keep (k : Fin n) (hk : k ∈ R.erase b) (ne : k ≠ a) :
      k ∈ (R.erase a).erase b := by
    simp only [Finset.mem_erase] at hk ⊢
    exact ⟨hk.1, ne, hk.2⟩
  by_cases eq : i = j
  · subst j
    simp only [reduce, ite_true, sub_self, abs_zero]
    exact le_max_left 0 bound
  · by_cases ia : i = a
    · subst i
      have ja : j ≠ a := Ne.symm eq
      have e : reduce D a b lambda 0 a j - reduce G a b lambda 0 a j =
          lambda * (D a j - G a j) + (1 - lambda) * (D b j - G b j) := by
        simp only [reduce, eq, ite_false, ite_true, add_zero]
        ring
      rw [e]
      exact (cert.2.2.2 j (keep j hj ja)).trans (le_max_right 0 bound)
    · by_cases ja : j = a
      · subst j
        have e : reduce D a b lambda 0 i a - reduce G a b lambda 0 i a =
            lambda * (D a i - G a i) + (1 - lambda) * (D b i - G b i) := by
          simp only [reduce, eq, ite_false, ite_true, add_zero]
          ring
        rw [e]
        exact (cert.2.2.2 i (keep i hi ia)).trans (le_max_right 0 bound)
      · simpa only [reduce, eq, ia, ja, ite_false] using
          (cert.2.2.1 i (keep i hi ia) j (keep j hj ja)).trans (le_max_right 0 bound)

/-- A projected reference preserves one-sided errors within a side and absolute
errors across the protected split. -/
theorem protected_split_consistency {n : ℕ} (D T T' : Matrix n) (R A : Finset (Fin n))
    (beta : ℝ) (split : ContainsSplit T R A beta) (good : Consistent D T R A beta)
    (a b : Fin n) (aA : a ∈ A) (bA : b ∈ A) (ab : a ≠ b)
    (lambda : ℝ) (weight : 0 ≤ lambda ∧ lambda ≤ 1)
    (newSplit : ContainsSplit T' (R.erase b) (A.erase b) beta)
    (untouched : ∀ i ∈ R.erase b, ∀ j ∈ R.erase b, i ≠ a → j ≠ a → T' i j = T i j)
    (inner : ∀ k ∈ R.erase b, k ≠ a → k ∈ A →
      lambda * T a k + (1 - lambda) * T b k ≤ T' a k)
    (outer : ∀ k ∈ R.erase b, k ≠ a → k ∉ A →
      lambda * T a k + (1 - lambda) * T b k = T' a k) :
    Consistent (reduce D a b lambda 0) T' (R.erase b) (A.erase b) beta := by
  have mem (i : Fin n) (hi : i ∈ R.erase b) : i ∈ A.erase b ↔ i ∈ A := by
    simp [(Finset.mem_erase.mp hi).1]
  have shr (i : Fin n) (hi : i ∈ R.erase b) : i ∈ R := (Finset.mem_erase.mp hi).2
  have aR := split.1 aA
  have bR := split.1 bA
  have aS : a ∈ R.erase b := Finset.mem_erase.mpr ⟨ab, aR⟩
  have strictMix (x y t : ℝ) (hx : x < t) (hy : y < t) :
      lambda * x + (1 - lambda) * y < t := by
    rcases weight.1.eq_or_lt with hzero | hpos
    · simpa [← hzero] using hy
    · linarith only [mul_lt_mul_of_pos_left hx hpos,
        mul_le_mul_of_nonneg_left hy.le (sub_nonneg.mpr weight.2)]
  have row (k : Fin n) (hk : k ∈ R.erase b) (ka : k ≠ a) :
      if k ∈ A then
        lambda * D a k + (1 - lambda) * D b k - T' a k < beta / 4
      else |lambda * D a k + (1 - lambda) * D b k - T' a k| < beta / 4 := by
    have first := good a aR k (shr k hk)
    have second := good b bR k (shr k hk)
    by_cases h : k ∈ A
    · simp only [aA, bA, h, iff_self, ite_true] at first second ⊢
      have hm := strictMix (D a k - T a k) (D b k - T b k) (beta / 4) first second
      linarith only [hm, inner k hk ka h]
    · simp only [aA, bA, h, iff_false, not_true_eq_false, ite_false] at first second ⊢
      have hlo := strictMix (-(D a k - T a k)) (-(D b k - T b k)) (beta / 4)
        (by linarith only [(abs_lt.mp first).1])
        (by linarith only [(abs_lt.mp second).1])
      have hhi := strictMix (D a k - T a k) (D b k - T b k) (beta / 4)
        (abs_lt.mp first).2 (abs_lt.mp second).2
      rw [abs_lt]
      constructor <;> linarith only [hlo, hhi, outer k hk ka h]
  intro i hi j hj
  simp only [mem i hi, mem j hj]
  by_cases eq : i = j
  · subst j
    simp only [reduce, ite_true, iff_self, newSplit.2.2.1.1 i hi, sub_self]
    linarith only [split.2.1]
  · by_cases ia : i = a
    · subst i
      have ja : j ≠ a := Ne.symm eq
      simpa only [reduce, eq, ite_false, ite_true, add_zero, aA, true_iff] using row j hj ja
    · by_cases ja : j = a
      · subst j
        rw [(newSplit.2.2.1.2.1 i hi a aS).2]
        simpa only [reduce, eq, ite_false, ite_true, add_zero, aA, iff_true] using row i hi ia
      · simpa only [reduce, eq, ia, ja, ite_false, untouched i hi j hj ia ja] using
          good i (shr i hi) j (shr j hj)

end SafeAgglomeration
