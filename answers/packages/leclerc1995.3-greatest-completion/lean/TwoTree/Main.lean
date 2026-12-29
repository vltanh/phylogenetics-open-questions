module

public import TwoTree.Defs
import Mathlib.Tactic

@[expose] public section
namespace TwoTree

private structure Good {X : Type} (h : Table X) : Prop where
  diag : ∀ i, h i i = 0
  symm : ∀ i j, h i j = h j i
  pos : ∀ i j, i ≠ j → 0 < h i j
  four : ∀ i j k l, h i j * h k l ≤ max (h i k * h j l) (h i l * h j k)

private theorem Good.nn {X : Type} {h : Table X} (hh : Good h) (i j : X) : 0 ≤ h i j := by
  by_cases eq : i = j
  · simp [eq, hh.diag]
  · exact (hh.pos i j eq).le

private theorem edge_ne {n} (p : Basis n) {i j} (e : p.edge i j) (hp : p.valid) : i ≠ j := by
  induction p with
  | base => exact e
  | grow p a b l r ih =>
    cases i <;> cases j
    · exact False.elim e
    · simp
    · simp
    · exact fun h => ih e hp.1 (Option.some.inj h)

private theorem good_extend {X : Type} {h : Table X} (hh : Good h) {a b : X}
    (hab : a ≠ b) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : Good (extend h a b u v) := by
  let row := fun i => max (u * h b i) (v * h a i) / h a b
  have den := hh.pos a b hab
  have rowpos (i) : 0 < row i := by
    apply div_pos _ den
    by_cases hi : b = i
    · exact lt_of_lt_of_le (mul_pos hv (hh.pos a i (hi ▸ hab))) (le_max_right ..)
    · exact lt_of_lt_of_le (mul_pos hu (hh.pos b i hi)) (le_max_left ..)
  have row4 (i j k) : row i * h j k ≤ max (row j * h i k) (row k * h i j) := by
    dsimp only [row]
    simp only [div_mul_eq_mul_div, max_div_div_right den.le, div_le_div_iff_of_pos_right den]
    rw [max_mul_of_nonneg _ _ (hh.nn j k)]
    apply max_le
    · calc
        u * h b i * h j k ≤ u * max (h b j * h i k) (h b k * h i j) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hh.four b i j k) hu.le
        _ ≤ _ := by
          rw [mul_max_of_nonneg _ _ hu.le, ← mul_assoc, ← mul_assoc]
          exact max_le_max (mul_le_mul_of_nonneg_right (le_max_left ..) (hh.nn i k))
            (mul_le_mul_of_nonneg_right (le_max_left ..) (hh.nn i j))
    · calc
        v * h a i * h j k ≤ v * max (h a j * h i k) (h a k * h i j) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hh.four a i j k) hv.le
        _ ≤ _ := by
          rw [mul_max_of_nonneg _ _ hv.le, ← mul_assoc, ← mul_assoc]
          exact max_le_max (mul_le_mul_of_nonneg_right (le_max_right ..) (hh.nn i k))
            (mul_le_mul_of_nonneg_right (le_max_right ..) (hh.nn i j))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; cases i <;> simp [extend, hh.diag]
  · intro i j; cases i <;> cases j <;> simp [extend, hh.symm]
  · intro i j hij; cases i <;> cases j
    · exact (hij rfl).elim
    · exact rowpos _
    · exact rowpos _
    · exact hh.pos _ _ (fun e => hij (congrArg some e))
  · intro i j k l
    cases i <;> cases j <;> cases k <;> cases l <;> simp only [extend, zero_mul, mul_zero, max_self]
    all_goals try rfl
    all_goals try apply hh.four
    all_goals try apply row4
    all_goals try exact le_max_left ..
    all_goals try exact le_max_right ..
    · exact (mul_nonneg (rowpos _).le (rowpos _).le).trans (le_max_left ..)
    · exact (le_of_eq (mul_comm ..)).trans (le_max_right ..)
    · exact (le_of_eq (mul_comm ..)).trans (le_max_left ..)
    · rename_i i j k
      change row i * h j k ≤ max (h i j * row k) (h i k * row j)
      simpa only [mul_comm, max_comm] using row4 i j k
    · exact mul_nonneg (rowpos _).le (rowpos _).le
    · rename_i i j k
      change h i j * row k ≤ max (row i * h j k) (h i k * row j)
      simpa only [mul_comm, max_comm, hh.symm] using row4 k i j
    · rename_i i j k
      change h i j * row k ≤ max (h i k * row j) (row i * h j k)
      simpa only [mul_comm, max_comm, hh.symm] using row4 k i j

private theorem good_fit {n} (p : Basis n) (hp : p.valid) : Good p.bracket := by
  induction p with
  | base w =>
    refine ⟨by intro i; simp [Basis.bracket], ?_, ?_, ?_⟩
    · intro i j; cases i <;> cases j <;> simp [Basis.bracket]
    · intro i j h; simpa [Basis.bracket, h] using Real.exp_pos _
    · intro i j k l; cases i <;> cases j <;> cases k <;> cases l <;>
        simp [Basis.bracket,
          mul_nonneg (Real.exp_nonneg w) (Real.exp_nonneg w)]
  | grow p a b l r ih => exact good_extend (ih hp.1) (edge_ne p hp.2 hp.1) (Real.exp_pos l) (Real.exp_pos r)

private theorem attached {X : Type} {h : Table X} (hh : Good h) {a b : X} (hab : a ≠ b)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    extend h a b u v none (some a) = u ∧ extend h a b u v none (some b) = v := by
  have den := hh.pos a b hab
  have hba := hh.symm b a
  simp [extend, hh.diag, hba, max_eq_left (mul_pos hu den).le,
    max_eq_right (mul_pos hv den).le, den.ne']

private theorem fit_agrees {n} (p : Basis n) (hp : p.valid) : p.agrees p.fit := by
  induction p with
  | base w => simp [Basis.agrees, Basis.fit, Basis.bracket]
  | grow p a b l r ih =>
    have e := attached (good_fit p hp.1) (edge_ne p hp.2 hp.1) (Real.exp_pos l) (Real.exp_pos r)
    exact ⟨ih hp.1, (congrArg Real.log e.1).trans (Real.log_exp _),
      (congrArg Real.log e.2).trans (Real.log_exp _)⟩

private theorem eq_on_edge {n} (p : Basis n) {d f : Table (Taxa n)}
    (sd : ∀ i j, d i j = d j i) (sf : ∀ i j, f i j = f j i)
    (hd : p.agrees d) (hf : p.agrees f) {i j} (he : p.edge i j) : d i j = f i j := by
  induction p with
  | base w =>
    cases i <;> cases j <;> first | exact (he rfl).elim | exact hd.trans hf.symm |
      exact (sd _ _).trans ((hd.trans hf.symm).trans (sf _ _))
  | grow p a b l r ih =>
    cases i <;> cases j
    · exact he.elim
    · rcases he with rfl | rfl
      · exact hd.2.1.trans hf.2.1.symm
      · exact hd.2.2.trans hf.2.2.symm
    · rcases he with rfl | rfl
      · exact (sd _ _).trans ((hd.2.1.trans hf.2.1.symm).trans (sf _ _))
      · exact (sd _ _).trans ((hd.2.2.trans hf.2.2.symm).trans (sf _ _))
    · exact ih (fun _ _ => sd _ _) (fun _ _ => sf _ _) hd.1 hf.1 he

open Classical in
private noncomputable def enc {X : Type} (d : Table X) (i j : X) : ℝ :=
  if i = j then 0 else Real.exp (d i j)

private theorem good_enc {X : Type} {d : Table X} (hd : TreeFn d) : Good (enc d) := by
  classical
  have sym := hd.2.1
  have es (i j) : enc d i j = enc d j i := by simp [enc, eq_comm, sym]
  have en (i j) : 0 ≤ enc d i j := by unfold enc; split <;> positivity
  have ez (i) : enc d i i = 0 := by simp [enc]
  refine ⟨ez, es, by intro i j h; simpa [enc, h] using Real.exp_pos (d i j), ?_⟩
  intro i j k l
  by_cases ij : i = j
  · subst j; rw [ez, zero_mul]; exact (mul_nonneg (en _ _) (en _ _)).trans (le_max_left ..)
  by_cases kl : k = l
  · subst l; rw [ez, mul_zero]; exact (mul_nonneg (en _ _) (en _ _)).trans (le_max_left ..)
  by_cases ik : i = k
  · subst k; rw [es j i]; exact (le_of_eq (mul_comm ..)).trans (le_max_right ..)
  by_cases il : i = l
  · subst l; rw [es k i, es j i]; exact (le_of_eq (mul_comm ..)).trans (le_max_left ..)
  by_cases jk : j = k
  · subst k; exact le_max_left ..
  by_cases jl : j = l
  · subst l; rw [es k j]; exact le_max_right ..
  have h4 := Real.exp_le_exp.mpr (hd.2.2 i j k l ij ik il jk jl kl)
  simpa [enc, ij, ik, il, jk, jl, kl, (Real.exp_monotone.map_max ..), Real.exp_add]
    using h4

private theorem tree_log {X : Type} {h : Table X} (hh : Good h) :
    TreeFn (fun i j => Real.log (h i j)) := by
  refine ⟨by simp [hh.diag], fun i j => congrArg _ (hh.symm i j), ?_⟩
  intro i j k l ij ik il jk jl kl
  apply Real.exp_le_exp.mp
  simpa [Real.exp_monotone.map_max, Real.exp_add, Real.exp_log (hh.pos _ _ ij),
    Real.exp_log (hh.pos _ _ kl), Real.exp_log (hh.pos _ _ ik), Real.exp_log (hh.pos _ _ jl),
    Real.exp_log (hh.pos _ _ il), Real.exp_log (hh.pos _ _ jk)] using hh.four i j k l

private theorem bracket_bounds {n} (p : Basis n) (hp : p.valid) {d : Table (Taxa n)}
    (hd : TreeFn d) (he : p.agrees d) : ∀ i j, enc d i j ≤ p.bracket i j := by
  induction p with
  | base w =>
    intro i j; cases i <;> cases j <;>
      simp_all [Basis.agrees, Basis.bracket, enc, hd.2.1 true false]
  | grow p a b l r ih =>
    let old : Table _ := fun i j => d (some i) (some j)
    have ho : TreeFn old := ⟨fun _ => hd.1 _, fun _ _ => hd.2.1 _ _,
      fun i j k m hij hik him hjk hjm hkm => hd.2.2 _ _ _ _ (Option.some_injective _ |>.ne hij)
        (Option.some_injective _ |>.ne hik) (Option.some_injective _ |>.ne him)
        (Option.some_injective _ |>.ne hjk) (Option.some_injective _ |>.ne hjm)
        (Option.some_injective _ |>.ne hkm)⟩
    have hold := ih hp.1 ho he.1
    have eqo (i j) : enc old i j = enc d (some i) (some j) := by
      by_cases e : i = j <;> simp [old, enc, e, Option.some.injEq]
    have hg := good_enc hd
    have hf := good_fit p hp.1
    have hab := edge_ne p hp.2 hp.1
    have sep := eq_on_edge p ho.2.1 (tree_log hf).2.1 he.1 (fit_agrees p hp.1) hp.2
    have denom : enc d (some a) (some b) = p.bracket a b := by
      rw [← eqo]; simp [enc, hab, sep, Real.exp_log (hf.pos a b hab)]
    have lhs : enc d none (some a) = Real.exp l := by simp [enc, he.2.1]
    have rhs : enc d none (some b) = Real.exp r := by simp [enc, he.2.2]
    have row (i) : enc d none (some i) ≤ extend p.bracket a b (Real.exp l) (Real.exp r) none (some i) := by
      apply (le_div_iff₀ (hf.pos a b hab)).mpr
      have h4 := hg.four none (some i) (some a) (some b)
      rw [denom, lhs, rhs, hg.symm (some i) (some b), hg.symm (some i) (some a), ← eqo, ← eqo] at h4
      exact h4.trans (max_le_max (mul_le_mul_of_nonneg_left (hold b i) (Real.exp_nonneg _))
        (mul_le_mul_of_nonneg_left (hold a i) (Real.exp_nonneg _)))
    intro i j
    cases i <;> cases j
    · exact le_of_eq (hg.diag none)
    · exact row _
    · rw [hg.symm]; exact row _
    · exact (eqo _ _).symm ▸ hold _ _

/-- Theorem 1. The triangle completion is the greatest four-point table in its edge fibre. -/
theorem greatest_fit {n} (p : Basis n) (hp : p.valid) :
    IsGreatest {d : Table (Taxa n) | TreeFn d ∧ p.agrees d} p.fit := by
  refine ⟨⟨tree_log (good_fit p hp), fit_agrees p hp⟩, ?_⟩
  intro d ⟨hd, he⟩ i j
  by_cases h : i = j
  · subst j; simp [Basis.fit, (good_fit p hp).diag, hd.1]
  · have le := bracket_bounds p hp hd he i j
    have lp := Real.log_le_log (Real.exp_pos (d i j)) (by simpa [enc,h] using le)
    simpa [Basis.fit] using lp

/-- Corollary 2. Any strictly increasing score is maximized uniquely at the fit. -/
theorem unique_optimizer {n} (p : Basis n) (hp : p.valid)
    (score : Table (Taxa n) → ℝ) (hs : StrictMono score)
    {d : Table (Taxa n)} (hd : TreeFn d) (he : p.agrees d) :
    score d ≤ score p.fit ∧ (score d = score p.fit ↔ d = p.fit) := by
  have le := (greatest_fit p hp).2 ⟨hd,he⟩
  refine ⟨hs.monotone le, ⟨fun eq => ?_, fun eq => congrArg score eq⟩⟩
  by_contra ne
  exact (hs (lt_of_le_of_ne le ne)).ne eq

/-- Corollary 2, weighted version. -/
theorem weighted_optimizer {n} (p : Basis n) (hp : p.valid)
    (w : Table (Taxa n)) (hw : ∀ i j, 0 < w i j)
    {d : Table (Taxa n)} (hd : TreeFn d) (he : p.agrees d) :
    total w d ≤ total w p.fit ∧ (total w d = total w p.fit ↔ d = p.fit) := by
  apply unique_optimizer p hp _ _ hd he
  intro x y h
  have ex : ∃ i j, x i j < y i j := by
    by_contra! h'
    exact h.not_ge h'
  obtain ⟨i, j, hlt⟩ := ex
  exact Finset.sum_lt_sum (fun q _ => mul_le_mul_of_nonneg_left (h.le q.1 q.2) (hw _ _).le)
    ⟨(i,j), Finset.mem_univ _, mul_lt_mul_of_pos_left hlt (hw i j)⟩

/-- Lemma 1. The positive-coordinate construction implements the additive triangle recurrence. -/
theorem triangle_step {n} (p : Basis n) (hp : p.valid) {a b i : Taxa n}
    (edge : p.edge a b) (ha : a ≠ i) (hb : b ≠ i) (l r : ℝ) :
    (p.grow a b l r).fit none (some i) =
      max (l + p.fit b i) (r + p.fit a i) - p.fit a b := by
  have hf := good_fit p hp
  have hp' : (p.grow a b l r).valid := ⟨hp, edge⟩
  apply Real.exp_injective
  rw [Basis.fit, Real.exp_log ((good_fit _ hp').pos _ _ (by intro h; cases h))]
  simp [Basis.fit, Basis.bracket, extend, Real.exp_sub, Real.exp_monotone.map_max, Real.exp_add,
    Real.exp_log (hf.pos b i hb), Real.exp_log (hf.pos a i ha),
    Real.exp_log (hf.pos a b (edge_ne p edge hp))]

/-- Corollary 3. A table of lower confidence limits is feasible precisely when the fit clears it. -/
theorem lower_bounds_iff {n} (p : Basis n) (hp : p.valid) (lower : Table (Taxa n)) :
    (∃ d, TreeFn d ∧ p.agrees d ∧ lower ≤ d) ↔ lower ≤ p.fit := by
  obtain ⟨ok, upper⟩ := greatest_fit p hp
  exact ⟨fun ⟨_, hd, he, hl⟩ => hl.trans (upper ⟨hd, he⟩), fun h => ⟨_, ok.1, ok.2, h⟩⟩

/-- Corollary 4. An undershot entry witnessing the largest absolute residual
certifies optimality for uniform approximation to the entire observed table. -/
theorem uniform_certificate {n} (p : Basis n) (hp : p.valid) (obs : Table (Taxa n))
    (R : ℝ) (hfit : ∀ i j, |obs i j - p.fit i j| ≤ R)
    (a b : Taxa n) (hw : obs a b - p.fit a b = R) :
    IsLeast {r : ℝ | ∃ d, TreeFn d ∧ p.agrees d ∧ ∀ i j, |obs i j - d i j| ≤ r} R := by
  have greatest := greatest_fit p hp
  refine ⟨⟨_, greatest.1.1, greatest.1.2, hfit⟩, ?_⟩
  intro r ⟨d, hd, he, hr⟩
  have ub := greatest.2 ⟨hd, he⟩ a b
  have hl := (le_abs_self (obs a b - d a b)).trans (hr a b)
  linarith

private theorem path_edge (n) : (pathBasis n).edge (lastVertex n) (prevVertex n) := by
  cases n with
  | zero => intro h; cases h
  | succ => exact Or.inl rfl

private theorem path_valid (n) : (pathBasis n).valid := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, path_edge n⟩

private theorem path_last_edge (n) : (pathBasis n).fit (lastVertex n) (prevVertex n) = 1 := by
  cases n with
  | zero => simp [pathBasis, Basis.fit, Basis.bracket, lastVertex, prevVertex]
  | succ n => exact (fit_agrees _ (path_valid (n+1))).2.1

/-- Proposition 5(a). The endpoint distance of the path fit increases by one at every step. -/
theorem path_endpoint (n) :
    (pathBasis n).fit (lastVertex n) (firstVertex n) = (n : ℝ) + 1 ∧
    (pathBasis n).fit (prevVertex n) (firstVertex n) = n := by
  induction n with
  | zero => simp [pathBasis, Basis.fit, Basis.bracket, lastVertex, prevVertex, firstVertex]
  | succ n ih =>
    refine ⟨?_, ?_⟩
    swap
    · change (pathBasis n).fit (lastVertex n) (firstVertex n) = _
      rw [ih.1, Nat.cast_succ]
    cases n with
    | zero =>
      change (pathBasis 1).fit none (some false) = _
      rw [show (pathBasis 1).fit none (some false) = 2 from (fit_agrees _ (path_valid 1)).2.2]
      norm_num
    | succ k =>
      have ha : lastVertex (k+1) ≠ firstVertex (k+1) := by simp [lastVertex, firstVertex]
      have hb : prevVertex (k+1) ≠ firstVertex (k+1) := by
        cases k <;> simp [prevVertex, lastVertex, firstVertex]
      rw [show (pathBasis (k+1+1)).fit (lastVertex _) (firstVertex _) = _ from
        triangle_step (pathBasis (k+1)) (path_valid _) (path_edge _) ha hb 1 2]
      rw [ih.1, ih.2, path_last_edge, Nat.cast_succ, Nat.cast_succ, max_eq_right (by linarith)]
      push_cast
      ring

/-- Proposition 5(b). Truncation is a metric, and the cheap edges are exactly the path.
Beyond the path edges the capped data never exceed two. -/
theorem truncated_properties (i j k : ℕ) :
    truncated i j = truncated j i ∧ (truncated i j = 0 ↔ i = j) ∧
    truncated i j ≤ truncated i k + truncated k j ∧ truncated i j ≤ 2 ∧
    (truncated i j = 1 ↔ i+1 = j ∨ j+1 = i) := by
  simp only [truncated]
  omega

/-- Proposition 5(c). For m+3 labels the endpoint overshoot is precisely m. -/
theorem path_overshoot (m : ℕ) :
    (pathBasis (m+1)).fit (lastVertex (m+1)) (firstVertex (m+1)) -
      (truncated 0 (m+2) : ℝ) = m := by
  rw [(path_endpoint _).1, show truncated 0 (m+2) = 2 by simp [truncated]]
  push_cast
  ring

private theorem first_label (n) : label (firstVertex n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem last_label (n) : label (lastVertex n) = n+1 := by cases n <;> rfl
private theorem prev_label (n) : label (prevVertex n) = n := by
  cases n with
  | zero => rfl
  | succ n => exact last_label n

/-- Proposition 5(b). The prescribed path-basis weights are precisely the capped observations. -/
theorem path_samples (n) :
    (pathBasis n).agrees (fun i j => (truncated (label i) (label j) : ℝ)) := by
  induction n with
  | zero => norm_num [pathBasis, Basis.agrees, label, truncated]
  | succ n ih =>
    refine ⟨ih, ?_, ?_⟩
    · change (truncated (n+2) (label (lastVertex n)) : ℝ) = 1
      rw [last_label, show truncated (n+2) (n+1) = 1 by simp [truncated]]
      norm_num
    · change (truncated (n+2) (label (prevVertex n)) : ℝ) = 2
      rw [prev_label, show truncated (n+2) n = 2 by simp [truncated]]
      norm_num

/-- Proposition 5(b), MST certificate. Every family of oriented pairs with i<j
has cost at least its cardinality, with equality exactly for consecutive pairs. -/
theorem path_cost (S : Finset (ℕ × ℕ)) (ho : ∀ q ∈ S, q.1 < q.2) :
    S.card ≤ ∑ q ∈ S, truncated q.1 q.2 ∧
    ((∑ q ∈ S, truncated q.1 q.2) = S.card ↔ ∀ q ∈ S, q.1 + 1 = q.2) := by
  have hle (q) (hq : q ∈ S) : 1 ≤ truncated q.1 q.2 := by
    have := ho q hq
    simp only [truncated]
    omega
  have low : (∑ _q ∈ S, 1) ≤ ∑ q ∈ S, truncated q.1 q.2 := Finset.sum_le_sum hle
  refine ⟨by simpa using low, ⟨?_, ?_⟩⟩
  · intro eq q hq
    by_contra hn
    have h := ho q hq
    have strict : 1 < truncated q.1 q.2 := by simp only [truncated]; omega
    have bad := Finset.sum_lt_sum hle ⟨q, hq, strict⟩
    simp [eq] at bad
  · intro h
    calc
      _ = ∑ _q ∈ S, 1 := Finset.sum_congr rfl (fun q hq =>
        (truncated_properties q.1 q.2 0).2.2.2.2.mpr (.inl (h q hq)))
      _ = _ := by simp

/-- Proposition 5(b), uniqueness of the minimum. Among all n-edge sets on labels
0 through n, the consecutive path edges are the unique set attaining the lower bound n. -/
theorem unique_path_edges (n : ℕ) :
    (consecutiveEdges n).card = n ∧
    (∑ q ∈ consecutiveEdges n, truncated q.1 q.2) = n ∧
    ∀ S : Finset (ℕ × ℕ), S.card = n → (∀ q ∈ S, q.1 < q.2 ∧ q.2 ≤ n) →
      n ≤ ∑ q ∈ S, truncated q.1 q.2 ∧
      ((∑ q ∈ S, truncated q.1 q.2) = n ↔ S = consecutiveEdges n) := by
  have card : (consecutiveEdges n).card = n := by
    unfold consecutiveEdges
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), Finset.card_range]
  have mem (q : ℕ × ℕ) : q ∈ consecutiveEdges n ↔ q.1+1 = q.2 ∧ q.2 ≤ n := by
    rcases q with ⟨i,j⟩
    simp only [consecutiveEdges, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨t, ht, rfl, rfl⟩
      exact ⟨rfl, ht⟩
    · rintro ⟨rfl, h⟩
      exact ⟨i,h,rfl,rfl⟩
  have ord (q) (hq : q ∈ consecutiveEdges n) : q.1 < q.2 := by
    have := (mem q).mp hq
    omega
  have cost : (∑ q ∈ consecutiveEdges n, truncated q.1 q.2) = n :=
    ((path_cost _ ord).2.mpr (fun q hq => ((mem q).mp hq).1)).trans card
  refine ⟨card, cost, ?_⟩
  intro S cs hS
  obtain ⟨lower, tight⟩ := path_cost S (fun q hq => (hS q hq).1)
  rw [cs] at lower tight
  refine ⟨lower, ⟨fun h => ?_, fun h => h ▸ cost⟩⟩
  apply Finset.eq_of_subset_of_card_le _ (by simp [card,cs])
  exact fun q hq => (mem q).mpr ⟨tight.mp h q hq, (hS _ hq).2⟩

end TwoTree
