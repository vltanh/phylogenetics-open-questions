module

public import LikelihoodRefinement.Defs

public section

namespace LikelihoodRefinement

/-- The symmetric transition weights starting at a fixed state sum to one. -/
theorem sum_transition {r : ℕ} (q : ℝ) (a : Fin r) :
    (∑ b : Fin r, transition q a b) = 1 := by
  have h : ∀ b : Fin r, transition q a b = q + if a = b then 1 - r * q else 0 := by
    intro b
    by_cases hab : a = b <;> simp [transition, hab] ; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- Each entry is nonnegative in the admissible transition interval. -/
theorem transition_nonneg {r : ℕ} (hr : 0 < r) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / (r : ℝ)) (a b : Fin r) :
    0 ≤ transition q a b := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h := (le_div_iff₀ hr').mp hq
  by_cases hab : a = b
  · simp only [transition, ite_eq_left hab]
    linarith
  · simpa [transition, hab] using hq0

/-- The conditional pruning probability of an entirely unobserved branch is one. -/
theorem unobserved_branch {X : Type} {r : ℕ} (q : ℕ → ℝ)
    (b : Branch X) (e : ℕ) (a : Fin r) :
    pruningBranch q (fun _ => none) b e a = 1 := by
  induction b generalizing e a with
  | tip taxon => rfl
  | fork left right hleft hright =>
    simp only [pruningBranch, hleft, hright, mul_one, sum_transition]

/-- The score identity implies independent-set extraction by deleting edge endpoints. -/
theorem independent_set_of_score_identity {n : ℕ} (G : Finset (Fin n × Fin n))
    (choice : Fin n → Resolution)
    (score : sparseScore G choice + (selected choice).card =
      sparseBaseline G + (activeEdges G choice).card) :
    ∃ S : Finset (Fin n), independentIn G S ∧ sparseBaseline G ≤ sparseScore G choice + S.card := by
  classical
  let selectedEdges := G.filter fun e => e.1 ∈ selected choice ∧ e.2 ∈ selected choice
  let removed := selectedEdges.image Prod.fst
  let retained := selected choice \ removed
  have hsubset : selectedEdges ⊆ activeEdges G choice := by
    intro e he
    obtain ⟨heG, h₁, h₂⟩ := Finset.mem_filter.mp he
    have hB₁ := (Finset.mem_filter.mp h₁).2
    have hB₂ := (Finset.mem_filter.mp h₂).2
    exact Finset.mem_filter.mpr ⟨heG, by simp [hB₁, hB₂]⟩
  have hremoved : removed.card ≤ (activeEdges G choice).card :=
    le_trans Finset.card_image_le (Finset.card_le_card hsubset)
  refine ⟨retained, ?_, ?_⟩
  · intro e he h
    obtain ⟨h₁, hnot⟩ := Finset.mem_sdiff.mp h.1
    have h₂ := (Finset.mem_sdiff.mp h.2).1
    have he' : e ∈ selectedEdges := Finset.mem_filter.mpr ⟨he, h₁, h₂⟩
    exact hnot (Finset.mem_image_of_mem Prod.fst he')
  · have hretained : (selected choice).card ≤ retained.card + removed.card :=
      Finset.card_le_card_sdiff_add_card
    omega

/-- An independent set realizes its exact score deficit when the score identity holds. -/
theorem realize_independent_set_of_score_identity {n : ℕ} (G : Finset (Fin n × Fin n))
    (S : Finset (Fin n)) (hind : independentIn G S)
    (score : ∀ choice, sparseScore G choice + (selected choice).card =
      sparseBaseline G + (activeEdges G choice).card) :
    ∃ choice : Fin n → Resolution, sparseScore G choice + S.card = sparseBaseline G := by
  classical
  let choice : Fin n → Resolution := fun i => if i ∈ S then .B else .A
  have hselected : selected choice = S := by
    ext i
    simp [selected, choice]
  have hactive : activeEdges G choice = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro e he h
    have h₁ : e.1 ∈ S := by
      by_contra hnot
      exact h.1 (by simp [choice, hnot])
    have h₂ : e.2 ∈ S := by
      by_contra hnot
      exact h.2 (by simp [choice, hnot])
    exact hind e he ⟨h₁, h₂⟩
  exact ⟨choice, by simpa [hselected, hactive] using score choice⟩

/-- The short-probability bounds separate any two strictly ordered parsimony scores. -/
theorem short_order_of_bounds {r B s t : ℕ} (hr : 2 ≤ r) (hB : 0 < B) (hst : s < t)
    {x y : ℝ}
    (hx : (1 / 2) * (shortProbability r B) ^ s ≤ x)
    (hy : y ≤ (2 * (r : ℝ)) ^ B * (shortProbability r B) ^ t) :
    y < x := by
  let a : ℝ := (2 * (r : ℝ)) ^ B
  let eps : ℝ := shortProbability r B
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have ha : 1 ≤ a := one_le_pow₀ (by linarith)
  have hapos : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hden : 0 < 8 * (r : ℝ) * B := by positivity
  have heps : 0 < eps := by unfold eps shortProbability; positivity
  have haeps : a * eps = (8 * (r : ℝ) * B)⁻¹ := by
    unfold eps shortProbability
    change a * (8 * (r : ℝ) * B * a)⁻¹ = _
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hapos.ne', one_mul]
  have hhalf : a * eps < 1 / 2 := by
    rw [haeps, inv_eq_one_div, div_lt_iff₀ hden]
    nlinarith [mul_nonneg (show 0 ≤ (r : ℝ) - 2 by linarith)
      (show 0 ≤ (B : ℝ) - 1 by linarith)]
  have heps1 : eps ≤ 1 := by
    have h := le_mul_of_one_le_left heps.le ha
    linarith
  calc
    y ≤ a * eps ^ t := hy
    _ ≤ a * eps ^ (s + 1) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one heps.le heps1 hst) hapos.le
    _ = (a * eps) * eps ^ s := by rw [pow_succ]; ring
    _ < (1 / 2) * eps ^ s := mul_lt_mul_of_pos_right hhalf (pow_pos heps _)
    _ ≤ x := hx

open Branch
noncomputable section

private def costs {X : Type} (x : Column X 2) (t : Branch X) : ℕ × ℕ :=
  (branchCost (by decide) x t 0, branchCost (by decide) x t 1)

private def combine (a b : ℕ × ℕ) : ℕ × ℕ :=
  (min (a.1 + b.1) (1 + a.2 + b.2), min (1 + a.1 + b.1) (a.2 + b.2))

private theorem min_two (h : 0 < 2) (f : Fin 2 → ℕ) :
    minState h f = min (f 0) (f 1) := by
  unfold minState
  apply le_antisymm
  · exact le_min (Finset.inf'_le f (Finset.mem_univ _)) (Finset.inf'_le f (Finset.mem_univ _))
  · apply Finset.le_inf'
    intro i _
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _

private theorem fork_pair {X : Type} (x : Column X 2) (a b : Branch X) :
    costs x (fork a b) = combine (costs x a) (costs x b) := by
  simp [costs, branchCost, min_two, stateCost, combine]

private theorem neutral {X : Type} (x : Column X 2) (t : Branch X) :
    combine (0, 0) (costs x t) = costs x t := by
  cases t with
  | tip i =>
    simp only [costs, branchCost]
    cases x i with
    | none => decide
    | some c => fin_cases c <;> decide
  | fork a b =>
    rw [fork_pair]
    simp only [combine, Prod.mk.injEq]
    omega

private def stepCost (r : Resolution) (a b t : ℕ × ℕ) : ℕ × ℕ :=
  match r with
  | .C => combine (combine a b) t
  | .A => combine a (combine b t)
  | .B => combine b (combine a t)

private theorem cost_step {n : ℕ} (x : Column (SpineTaxon n) 2) (c : Fin n → Resolution)
    (i : Fin n) (is : List (Fin n)) :
    costs x (spineTail c (i :: is)) = stepCost (c i)
      (costs x (port i false)) (costs x (port i true)) (costs x (spineTail c is)) := by
  cases h : c i <;> simp [spineTail, h, fork_pair, stepCost]

/-- A vertex without observations on either port leaves the binary message unchanged. -/
private theorem spine_filter {n : ℕ} (x : Column (SpineTaxon n) 2) (c : Fin n → Resolution)
    (p : Fin n → Bool)
    (h : ∀ i, p i = false → ∀ s, costs x (port i s) = (0,0))
    (l : List (Fin n)) :
    costs x (spineTail c l) = costs x (spineTail c (l.filter p)) := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    rw [cost_step, List.filter_cons, ih]
    cases e : p i
    · simp only [Bool.false_eq_true, ↓reduceIte, h i e]
      cases c i <;> simp only [stepCost, show combine (0,0) (0,0) = (0,0) by decide, neutral]
    · simp only [↓reduceIte, cost_step]

private def finish (t : ℕ × ℕ) := min (combine (0,1) t).1 (combine (0,1) t).2

private theorem root_pair {n : ℕ} (x : Column (SpineTaxon n) 2) (c : Fin n → Resolution)
    (h : x (.inr false) = some 0) :
    rootFreeCost (by decide) x (rootedSpine c) =
      finish (costs x (spineTail c (List.finRange n))) := by
  have hleft : costs x (tip (.inr false)) = (0,1) := by
    simp [costs, branchCost, h, stateCost]
  rw [rootFreeCost, min_two]
  change min (costs x (rootedSpine c)).1 (costs x (rootedSpine c)).2 = _
  rw [rootedSpine, fork_pair, hleft]
  rfl

private theorem vertex_score {n : ℕ} (c : Fin n → Resolution) (v : Fin n) :
    rootFreeCost (by decide) (vertexColumn v) (rootedSpine c) +
      (if c v = .B then 1 else 0) = 2 := by
  let p := fun i : Fin n => decide (i = v)
  have h (i : Fin n) (e : p i = false) (s : Bool) :
      costs (vertexColumn v) (port i s) = (0,0) := by
    have ne : i ≠ v := by simpa [p] using e
    simp [port, costs, branchCost, vertexColumn, ne, min_two, stateCost]
  have hf : (List.finRange n).filter p = [v] := by
    apply ((List.pairwise_lt_finRange n).filter p).eq_of_mem_iff (by simp)
    simp [p]
  rw [root_pair _ _ rfl, spine_filter _ c p h, hf, cost_step]
  have ha : costs (vertexColumn v) (port v false) = (1,0) := by
    simp [port, costs, branchCost, vertexColumn, min_two, stateCost]
  have hb : costs (vertexColumn v) (port v true) = (0,1) := by
    simp [port, costs, branchCost, vertexColumn, min_two, stateCost]
  have ht : costs (vertexColumn v) (spineTail c []) = (1,0) := by
    simp [spineTail, costs, branchCost, vertexColumn, endpointState, stateCost]
  rw [ha, hb, ht]
  cases c v <;> decide

private theorem edge_score {n : ℕ} (c : Fin n → Resolution) (e : Fin n × Fin n)
    (he : e.1 < e.2) :
    rootFreeCost (by decide) (edgeColumn e) (rootedSpine c) =
      2 + (if c e.1 ≠ .A ∧ c e.2 ≠ .A then 1 else 0) := by
  let p := fun i : Fin n => decide (i = e.1 ∨ i = e.2)
  have h (i : Fin n) (hi : p i = false) (s : Bool) :
      costs (edgeColumn e) (port i s) = (0,0) := by
    have ne : ¬ (i = e.1 ∨ i = e.2) := of_decide_eq_false hi
    simp [port, costs, branchCost, edgeColumn, ne, min_two, stateCost]
  have hf : (List.finRange n).filter p = [e.1,e.2] := by
    apply ((List.pairwise_lt_finRange n).filter p).eq_of_mem_iff (by simp [he])
    simp [p]
  rw [root_pair _ _ rfl, spine_filter _ c p h, hf, cost_step, cost_step]
  have ha (i : Fin n) (hi : i = e.1 ∨ i = e.2) :
      costs (edgeColumn e) (port i false) = (0,1) := by
    simp [port, costs, branchCost, edgeColumn, hi, min_two, stateCost]
  have hb (i : Fin n) (hi : i = e.1 ∨ i = e.2) :
      costs (edgeColumn e) (port i true) = (1,0) := by
    simp [port, costs, branchCost, edgeColumn, hi, min_two, stateCost]
  have ht : costs (edgeColumn e) (spineTail c []) = (1,0) := by
    simp [spineTail, costs, branchCost, edgeColumn, endpointState, stateCost]
  rw [ha _ (.inl rfl), ha _ (.inr rfl), hb _ (.inl rfl), hb _ (.inr rfl), ht]
  cases c e.1 <;> cases c e.2 <;> decide

theorem sparse_score_identity {n : ℕ} (G : Finset (Fin n × Fin n))
    (ordered : ∀ e ∈ G, e.1 < e.2) (choice : Fin n → Resolution) :
    sparseScore G choice + (selected choice).card =
      sparseBaseline G + (activeEdges G choice).card := by
  have vertices := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => vertex_score choice i)
  have edgeSum := Finset.sum_congr (s₁ := G) rfl
    (fun e he => edge_score choice e (ordered e he))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at vertices edgeSum
  rw [sparseScore, selected, activeEdges, sparseBaseline, Finset.card_filter,
    Finset.card_filter, edgeSum]
  omega

theorem sparse_independent_set_extraction {n : ℕ} (G : Finset (Fin n × Fin n))
    (ordered : ∀ e ∈ G, e.1 < e.2) (choice : Fin n → Resolution) :
    ∃ S : Finset (Fin n), independentIn G S ∧ sparseBaseline G ≤ sparseScore G choice + S.card :=
  independent_set_of_score_identity G choice (sparse_score_identity G ordered choice)

theorem sparse_independent_set_realization {n : ℕ} (G : Finset (Fin n × Fin n))
    (ordered : ∀ e ∈ G, e.1 < e.2) (S : Finset (Fin n)) (independent : independentIn G S) :
    ∃ choice : Fin n → Resolution, sparseScore G choice + S.card = sparseBaseline G :=
  realize_independent_set_of_score_identity G S independent (sparse_score_identity G ordered)


/-- A pruning weight with a specified parsimony exponent and uniform constants. -/
private structure Sandwich (e : ℝ) (s : ℕ) (lo hi x : ℝ) : Prop where
  lo_nonneg : 0 ≤ lo
  hi_nonneg : 0 ≤ hi
  lower : lo * e ^ s ≤ x
  upper : x ≤ hi * e ^ s

private theorem Sandwich.nonneg {e a b x : ℝ} {s : ℕ} (h : Sandwich e s a b x)
    (he : 0 ≤ e) : 0 ≤ x := (mul_nonneg h.lo_nonneg (pow_nonneg he _)).trans h.lower

private theorem Sandwich.mul {e a b c d x y : ℝ} {s t : ℕ}
    (p : Sandwich e s a b x) (q : Sandwich e t c d y) (he : 0 ≤ e) :
    Sandwich e (s+t) (a*c) (b*d) (x*y) := by
  refine ⟨mul_nonneg p.lo_nonneg q.lo_nonneg, mul_nonneg p.hi_nonneg q.hi_nonneg, ?_, ?_⟩
  · rw [pow_add, mul_mul_mul_comm]
    exact mul_le_mul p.lower q.lower (mul_nonneg q.lo_nonneg (pow_nonneg he _)) (p.nonneg he)
  · rw [pow_add, mul_mul_mul_comm]
    exact mul_le_mul p.upper q.upper (q.nonneg he) (mul_nonneg p.hi_nonneg (pow_nonneg he _))

private theorem Sandwich.enlarge {e a b c x : ℝ} {s : ℕ} (p : Sandwich e s a b x)
    (h : b ≤ c) (he : 0 ≤ e) : Sandwich e s a c x :=
  ⟨p.lo_nonneg, p.hi_nonneg.trans h, p.lower,
    p.upper.trans (mul_le_mul_of_nonneg_right h (pow_nonneg he _))⟩

private theorem weighted_min {r : ℕ} (hr : 0 < r) {e a b : ℝ}
    (he : 0 ≤ e) (he1 : e ≤ 1) (s : Fin r → ℕ) (x : Fin r → ℝ)
    (h : ∀ i, Sandwich e (s i) a b (x i)) :
    Sandwich e (minState hr s) a (r * b) (∑ i, x i) := by
  obtain ⟨i,hi,hm⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
    ⟨⟨0,hr⟩,Finset.mem_univ _⟩ s
  refine ⟨(h i).lo_nonneg, mul_nonneg (by positivity) (h i).hi_nonneg, ?_, ?_⟩
  · rw [minState, hm]
    exact (h i).lower.trans (Finset.single_le_sum (fun j _ => (h j).nonneg he) hi)
  · calc
      _ ≤ ∑ _i : Fin r, b * e ^ minState hr s := by
        refine Finset.sum_le_sum fun j hj => (h j).upper.trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he he1
          (Finset.inf'_le s hj)) (h j).hi_nonneg
      _ = _ := by simp [mul_assoc]

private theorem short_transition {r : ℕ} (hr : 2 ≤ r) {e b t : ℝ}
    (he : 0 ≤ e) (hb : b = 1 - 2*r*e) (hb0 : 0 ≤ b)
    (h : e ≤ t ∧ t ≤ 2*e) (i j : Fin r) :
    Sandwich e (stateCost i j) b 2 (transition t i j) := by
  have hr' : 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hb1 : b ≤ 1 := by rw [hb]; exact sub_le_self _ (by positivity)
  refine ⟨hb0, by norm_num, ?_, ?_⟩
  · by_cases hij : i = j
    · simp only [stateCost, transition, hij, ↓reduceIte, pow_zero, mul_one]
      nlinarith [mul_le_mul_of_nonneg_left h.2 (show 0 ≤ (r : ℝ) by positivity)]
    · simp only [stateCost, transition, hij, ↓reduceIte, pow_one]
      exact (mul_le_of_le_one_left he hb1).trans h.1
  · by_cases hij : i = j
    · simp only [stateCost, transition, hij, ↓reduceIte, pow_zero, mul_one]
      exact (sub_le_self _ (mul_nonneg (by linarith) (he.trans h.1))).trans (by norm_num)
    · simpa [stateCost, transition, hij] using h.2

private theorem short_branch {X : Type} {r : ℕ} (hr : 2 ≤ r) {e b : ℝ}
    (he : 0 ≤ e) (he1 : e ≤ 1) (hb : b = 1 - 2*r*e) (hb0 : 0 ≤ b)
    (q : ℕ → ℝ) (x : Column X r) (T : Branch X) (m : ℕ) (i : Fin r)
    (box : ∀ k, m ≤ k → k < m + branchEdges T → e ≤ q k ∧ q k ≤ 2*e) :
    Sandwich e (branchCost (by omega) x T i) (b ^ branchEdges T)
      ((2*(r:ℝ)) ^ branchEdges T / r) (pruningBranch q x T m i) := by
  have hr' : 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : 0 < (r : ℝ) := by linarith
  induction T generalizing m i with
  | tip v =>
    have h := box m le_rfl (by simp [branchEdges])
    rw [branchCost, pruningBranch, branchEdges, pow_one, pow_one,
      mul_div_cancel_right₀ _ hr0.ne']
    cases x v with
    | none =>
      simp only
      refine ⟨hb0, by norm_num, ?_, by norm_num⟩
      rw [pow_zero, mul_one, hb]
      exact sub_le_self _ (by positivity)
    | some j => exact short_transition hr he hb hb0 h i j
  | fork l u ihl ihu =>
    rw [branchEdges] at box
    have ht := short_transition hr he hb hb0 (box m le_rfl (by omega)) i
    have hl := fun j => ihl (m+1) j (by intro k hk hk'; apply box k <;> omega)
    have hu := fun j => ihu (m+1+branchEdges l) j (by intro k hk hk'; apply box k <;> omega)
    rw [branchCost, pruningBranch, branchEdges]
    have f := weighted_min (r := r) (by omega) he he1 _ _
      (fun j => (((ht j).mul (hl j) he).mul (hu j) he))
    rw [pow_add, pow_add, pow_one]
    refine f.enlarge ?_ he
    rw [pow_add, pow_add, pow_one]
    field_simp
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (2 * r) ^ branchEdges l by positivity)
      (show (0 : ℝ) ≤ (2 * r) ^ branchEdges u by positivity)]

private theorem short_site {X : Type} {r : ℕ} (hr : 2 ≤ r) {e b : ℝ}
    (he : 0 ≤ e) (he1 : e ≤ 1) (hb : b = 1 - 2*r*e) (hb0 : 0 ≤ b)
    (q : ℕ → ℝ) (x : Column X r) (T : Tree X)
    (box : ∀ k < edges T, e ≤ q k ∧ q k ≤ 2*e) :
    Sandwich e (siteCost (by omega) T x) (b ^ edges T)
      ((2*(r:ℝ)) ^ edges T) (normalizedSite q T x) := by
  have hr' : 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : 0 < (r : ℝ) := by linarith
  unfold edges at box ⊢
  have bounds := short_branch hr he he1 hb hb0 q x
  have h₁ := fun i => bounds T.first 0 i (by intro k hk hk'; apply box k; omega)
  have h₂ := fun i => bounds T.second (branchEdges T.first) i
    (by intro k hk hk'; apply box k; omega)
  have h₃ := fun i => bounds T.third (branchEdges T.first + branchEdges T.second) i
    (by intro k hk hk'; apply box k; omega)
  have f := weighted_min (r := r) (by omega) he he1 _ _
    (fun i => (((h₁ i).mul (h₂ i) he).mul (h₃ i) he))
  rw [pow_add, pow_add]
  refine f.enlarge ?_ he
  rw [pow_add, pow_add]
  field_simp
  nlinarith

private theorem short_base {r B : ℕ} (hr : 2 ≤ r) (hB : 0 < B) :
    let e := shortProbability r B
    0 < e ∧ e ≤ 1 ∧ 0 ≤ 1 - 2*r*e ∧ (1 / 2 : ℝ) ≤ (1 - 2*r*e) ^ B := by
  let e := shortProbability r B
  have hr' : 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hB' : 1 ≤ (B : ℝ) := by exact_mod_cast hB
  have he : 0 < e := by unfold e shortProbability; positivity
  have hpow : (1 : ℝ) ≤ (2 * r) ^ B := one_le_pow₀ (by linarith)
  have hs : (B : ℝ) * (2*r*e) ≤ 1/2 := by
    unfold e shortProbability
    field_simp
    linarith
  have hbase : 2 * (r:ℝ) * e ≤ 1/2 :=
    (le_mul_of_one_le_left (by positivity) hB').trans hs
  have hsmall : e ≤ 1 := by
    have : e ≤ 2 * (r : ℝ) * e := le_mul_of_one_le_left he.le (by linarith)
    linarith
  refine ⟨he, hsmall, sub_nonneg.mpr (hbase.trans (by norm_num)), ?_⟩
  change (1/2:ℝ) ≤ (1 - 2 * r * e) ^ B
  rw [sub_eq_add_neg]
  exact le_trans (by linarith) (one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(2*r*e)) B)

theorem uniform_short_bounds {X : Type} {r l : ℕ} (hr : 2 ≤ r) (hl : 0 < l)
    (T : Tree X) (_hT : complete T) (data : Alignment X r l) (_obs : allObservedSomewhere data)
    (q : ℕ → ℝ)
    (box : ∀ e < edges T, shortProbability r (edges T * l) ≤ q e ∧
      q e ≤ 2 * shortProbability r (edges T * l)) :
    let B := edges T * l
    let s := parsimony (Nat.lt_trans Nat.zero_lt_one hr : 0 < r) T data
    (1 / 2) * (shortProbability r B) ^ s ≤ normalizedAlignment q T data ∧
      normalizedAlignment q T data ≤ (2 * (r : ℝ)) ^ B * (shortProbability r B) ^ s := by
  have pos (t : Branch X) : 0 < branchEdges t := by
    cases t <;> simp [branchEdges]
  have hp : 0 < edges T * l := Nat.mul_pos (by unfold edges; have := pos T.first; omega) hl
  let e := shortProbability r (edges T * l)
  let b := 1 - 2 * (r : ℝ) * e
  obtain ⟨he,he1,hb,hhalf⟩ := short_base hr hp
  have h (i : Fin l) := short_site hr he.le he1 rfl hb q (data i) T box
  have hlow : (∏ i, b ^ edges T * e ^ siteCost (by omega) T (data i)) ≤
      normalizedAlignment q T data :=
    Finset.prod_le_prod₀ (fun i _ => mul_nonneg (h i).lo_nonneg (pow_nonneg he.le _))
      (fun i _ => (h i).lower)
  have hup : normalizedAlignment q T data ≤
      ∏ i, (2 * (r : ℝ)) ^ edges T * e ^ siteCost (by omega) T (data i) :=
    Finset.prod_le_prod₀ (fun i _ => (h i).nonneg he.le) (fun i _ => (h i).upper)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul, Finset.prod_pow_eq_pow_sum] at hlow hup
  exact ⟨(mul_le_mul_of_nonneg_right hhalf (pow_nonneg he.le _)).trans hlow, hup⟩
theorem short_preserves_strict_order {X : Type} {r l : ℕ} (hr : 2 ≤ r) (hl : 0 < l)
    (T U : Tree X) (hT : complete T) (hU : complete U) (hE : edges T = edges U)
    (data : Alignment X r l) (obs : allObservedSomewhere data) (q p : ℕ → ℝ)
    (qBox : ∀ e < edges T, shortProbability r (edges T * l) ≤ q e ∧
      q e ≤ 2 * shortProbability r (edges T * l))
    (pBox : ∀ e < edges U, shortProbability r (edges U * l) ≤ p e ∧
      p e ≤ 2 * shortProbability r (edges U * l))
    (comparison : parsimony (Nat.lt_trans Nat.zero_lt_one hr : 0 < r) T data < parsimony (Nat.lt_trans Nat.zero_lt_one hr : 0 < r) U data) :
    normalizedAlignment p U data < normalizedAlignment q T data := by
  have h := (uniform_short_bounds hr hl U hU data obs p pBox).2
  rw [← hE] at h
  have ht : 0 < branchEdges T.first := by cases T.first <;> simp [branchEdges]
  exact short_order_of_bounds hr (Nat.mul_pos (by unfold edges; omega) hl) comparison
    (uniform_short_bounds hr hl T hT data obs q qBox).1 h


private structure Profile {r : ℕ} (f : Fin r → ℝ) : Prop where
  pos : ∀ i, 0 ≤ f i
  total : (∑ i, f i) ≤ 1

private theorem Profile.le {r : ℕ} {f : Fin r → ℝ} (p : Profile f) (i : Fin r) :
    f i ≤ 1 :=
  (Finset.single_le_sum (fun j _ => p.pos j) (Finset.mem_univ i)).trans p.total

private theorem Profile.mul {r : ℕ} {f g : Fin r → ℝ} (p : Profile f) (q : Profile g) :
    Profile (fun i => f i * g i) := by
  refine ⟨fun i => mul_nonneg (p.pos i) (q.pos i), ?_⟩
  exact (Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (p.pos i) (q.le i)).trans p.total

private theorem Profile.bound {r : ℕ} {f g : Fin r → ℝ} (p : Profile f)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, g i ≤ c) : (∑ i, f i * g i) ≤ c := by
  calc
    _ ≤ ∑ i, f i * c := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.pos i)
    _ = (∑ i, f i) * c := (Finset.sum_mul _ _ _).symm
    _ ≤ c := mul_le_of_le_one_left hc p.total

private theorem transition_col {r : ℕ} (t : ℝ) (i : Fin r) :
    (∑ j : Fin r, transition t j i) = 1 := by
  convert sum_transition t i using 1
  exact Finset.sum_congr rfl (fun j _ => by simp [transition, eq_comm])

private theorem constant_branch {X : Type} {r : ℕ} (hr : 0 < r) (q : ℕ → ℝ)
    (z : Fin r) (T : Branch X) (m : ℕ)
    (hq : ∀ k, m ≤ k → k < m + branchEdges T → 0 ≤ q k ∧ q k ≤ 1/(r:ℝ)) :
    let f := pruningBranch q (fun _ => some z) T m
    Profile f ∧ ∀ k, m ≤ k → k < m + branchEdges T →
      ∀ i, f i ≤ 1 - ((r:ℝ)-1)*q k := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  induction T generalizing m with
  | tip x =>
    simp only [branchEdges] at hq
    have hm := hq m le_rfl (by omega)
    simp only [pruningBranch, branchEdges]
    constructor
    · refine ⟨?_, ?_⟩
      · intro i; simpa [pruningBranch] using transition_nonneg hr hm.1 hm.2 i z
      · simpa [pruningBranch] using (transition_col (q m) z).le
    · intro k hk hk' i
      have e : k = m := by omega
      rw [e]
      simp only [transition]
      split_ifs <;> linarith [(le_div_iff₀ hr').mp hm.2]
  | fork a b ha hb =>
    rw [branchEdges] at hq
    have hm := hq m le_rfl (by omega)
    obtain ⟨pa,ba⟩ := ha (m+1) (by intro k hk hk'; apply hq k <;> omega)
    obtain ⟨pb,bb⟩ := hb (m+1+branchEdges a) (by intro k hk hk'; apply hq k <;> omega)
    let u := pruningBranch q (fun _ => some z) a (m+1)
    let v := pruningBranch q (fun _ => some z) b (m+1+branchEdges a)
    have hprob := transition_nonneg hr hm.1 hm.2
    have ht (i : Fin r) : Profile (transition (q m) i) := ⟨hprob i,(sum_transition _ i).le⟩
    have heq (i : Fin r) :
        pruningBranch q (fun _ => some z) (fork a b) m i =
        ∑ j, transition (q m) i j * (u j * v j) := by simp [pruningBranch, u, v, mul_assoc]
    constructor
    · constructor
      · intro i; rw [heq]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hprob i j) ((pa.mul pb).pos j)
      · simp_rw [heq]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, transition_col, one_mul]
        exact (pa.mul pb).total
    · intro k hk hk' i
      have hdiag : 0 ≤ 1 - ((r:ℝ)-1)*q k := by
        have h := hq k hk (by simpa [branchEdges] using hk')
        linarith [(le_div_iff₀ hr').mp h.2]
      rw [heq]
      by_cases h : k = m
      · simp_rw [show ∀ j, transition (q m) i j * (u j * v j) =
            u j * v j * transition (q m) i j from fun _ => mul_comm _ _]
        apply (pa.mul pb).bound hdiag
        intro j
        rw [h]
        unfold transition
        split_ifs <;> linarith [(le_div_iff₀ hr').mp hm.2]
      · apply (ht i).bound hdiag
        intro j
        rw [branchEdges] at hk'
        by_cases l : k < m+1+branchEdges a
        · exact (mul_le_of_le_one_right (pa.pos j) (pb.le j)).trans (ba k (by omega) l j)
        · exact (mul_le_of_le_one_left (pb.pos j) (pa.le j)).trans (bb k (by omega) (by omega) j)
theorem constant_site_controls_edge_path {X : Type} {r : ℕ} (hr : 2 ≤ r)
    (T : Tree X) (_hT : complete T) (q : ℕ → ℝ) (hq : admissible r (edges T) q)
    (e : ℕ) (he : e < edges T) :
    normalizedSite q T (fun _ => some (⟨0, Nat.lt_trans Nat.zero_lt_one hr⟩ : Fin r)) ≤ 1 - ((r : ℝ) - 1) * q e := by
  have hr' : 0 < (r:ℝ) := by positivity
  let z : Fin r := ⟨0,by omega⟩
  have h := hq e he
  have hd : 0 ≤ 1 - ((r:ℝ)-1)*q e := by
    linarith [(le_div_iff₀ hr').mp h.2]
  unfold admissible edges at hq
  unfold edges at he
  have br := constant_branch (X := X) (r := r) (by omega) q z
  obtain ⟨p₁,h₁⟩ := br T.first 0 (by intro k _ hk; apply hq; omega)
  obtain ⟨p₂,h₂⟩ := br T.second (branchEdges T.first) (by intro k _ hk; apply hq; omega)
  obtain ⟨p₃,h₃⟩ := br T.third (branchEdges T.first + branchEdges T.second)
    (by intro k _ hk; apply hq; omega)
  by_cases h₃' : branchEdges T.first + branchEdges T.second ≤ e
  · exact (p₁.mul p₂).bound hd (h₃ e h₃' he)
  unfold normalizedSite
  simp_rw [mul_comm (_ * _) (pruningBranch _ _ T.third _ _)]
  apply p₃.bound hd
  intro i
  by_cases h₁' : e < branchEdges T.first
  · exact (mul_le_of_le_one_right (p₁.pos i) (p₂.le i)).trans (h₁ e (by omega) (by omega) i)
  · exact (mul_le_of_le_one_left (p₂.pos i) (p₁.le i)).trans (h₂ e (by omega) (by omega) i)

end
end LikelihoodRefinement
