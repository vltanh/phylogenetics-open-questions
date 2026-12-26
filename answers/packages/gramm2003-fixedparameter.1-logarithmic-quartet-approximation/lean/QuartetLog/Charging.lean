module

public import QuartetLog.Results

public section
namespace QuartetLog

/-- For the cap used by the solver, strictly more than three quarters of
the leaves have every off-path subtree at or below the cap. -/
theorem balanced_three_quarters (t : Shape) (hm : 3 ≤ t.size) :
    3 * t.size < 4 * t.balancedCount (3 * t.size / 4) := by
  have h := many_balanced t (3 * t.size / 4) (by omega) (by omega)
  omega

/-- Count incidences of fixed-arity rows with their labels. -/
theorem support_incidence {α : Type} [DecidableEq α] (labels : Finset α)
    (rows : Finset (Finset α)) (arity : Nat)
    (supports : ∀ s ∈ rows, s ⊆ labels ∧ s.card = arity) :
    ∑ a ∈ labels, (rows.filter (fun s => a ∈ s)).card = arity * rows.card := by
  calc
    _ = ∑ a ∈ labels, ∑ s ∈ rows, if a ∈ s then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [← Finset.sum_filter]
      simp
    _ = ∑ s ∈ rows, ∑ a ∈ labels, if a ∈ s then 1 else 0 := Finset.sum_comm
    _ = ∑ _s ∈ rows, arity := by
      apply Finset.sum_congr rfl
      intro s hs
      have hl : labels.filter (fun a => a ∈ s) = s := by
        ext a
        simp only [Finset.mem_filter]
        exact ⟨And.right, fun h => ⟨(supports s hs).1 h, h⟩⟩
      rw [← Finset.sum_filter, hl]
      simpa using (supports s hs).2
    _ = _ := by simp [Nat.mul_comm]

/-- A complete quartet table has an anchor incident to at most its average
number of reference errors, counted on the actual erroneous supports. -/
theorem cheap_quartet_anchor {α : Type} [DecidableEq α] (labels : Finset α)
    (ne : labels.Nonempty) (errors : Finset (Finset α))
    (supports : ∀ s ∈ errors, s ⊆ labels ∧ s.card = 4) :
    ∃ a ∈ labels, labels.card * (errors.filter (fun s => a ∈ s)).card ≤ 4 * errors.card := by
  classical
  let e := fun a => (errors.filter (fun s => a ∈ s)).card
  change ∃ a ∈ labels, labels.card * e a ≤ 4 * errors.card
  have hsum : ∑ a ∈ labels, e a = 4 * errors.card :=
    support_incidence labels errors 4 supports
  by_contra! hall
  obtain ⟨a, ha⟩ := ne
  have hlt : (∑ _a ∈ labels, 4 * errors.card) < ∑ a ∈ labels, labels.card * e a :=
    Finset.sum_lt_sum (fun x hx => (hall x hx).le) ⟨a, ha, hall a ha⟩
  rw [← Finset.mul_sum labels e, hsum] at hlt
  simp at hlt

/-- Disjoint child label sets cannot charge the same reference error. -/
theorem disjoint_error_budget {α ι : Type} [DecidableEq α] (nodes : Finset ι)
    (X : ι → Finset α) (errors : Finset (Finset α)) (arity : Nat) (positive : 0 < arity)
    (separate : (nodes : Set ι).PairwiseDisjoint X)
    (hcard : ∀ s ∈ errors, s.card = arity) :
    ∑ i ∈ nodes, (errors.filter (fun s => s ⊆ X i)).card ≤ errors.card := by
  let localErrors := fun i => errors.filter (fun s => s ⊆ X i)
  have hdisjoint : (nodes : Set ι).PairwiseDisjoint localErrors := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro s hsi hsj
    obtain ⟨hs, hsubi⟩ := Finset.mem_filter.mp hsi
    have hsubj := (Finset.mem_filter.mp hsj).2
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hcard s hs]; exact positive)
    exact Finset.disjoint_left.mp (separate hi hj hij) (hsubi ha) (hsubj ha)
  change (∑ i ∈ nodes, (localErrors i).card) ≤ errors.card
  rw [← Finset.card_biUnion hdisjoint]
  apply Finset.card_le_card
  intro s hs
  obtain ⟨i, _, hsi⟩ := Finset.mem_biUnion.mp hs
  exact (Finset.mem_filter.mp hsi).1

/-- The smallest geometric cutoff actually ends every path on which
nonterminal calls have three or more labels. -/
theorem path_stops (m d : Nat) (sizes : Nat → ℚ) (initial : sizes 0 = m)
    (shrink : ∀ i, 8 * sizes (i + 1) ≤ 7 * sizes i)
    (cutoff : m * 7^d ≤ 8^d) : sizes d ≤ 1 := by
  have h := path_decay sizes shrink d
  rw [initial] at h
  have hcut : (m : ℚ) * 7^d ≤ 8^d := by exact_mod_cast cutoff
  have hpow : 0 < (8 : ℚ)^d := by positivity
  exact le_of_mul_le_mul_left (by linarith) hpow

private theorem cutoff_at_limit (m : Nat) : m * 7^(7*m) ≤ 8^(7*m) := by
  have bernoulli (d : Nat) : (7+d) * 7^d ≤ 7 * 8^d := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hs : 7 * (7+(d+1)) ≤ 8 * (7+d) := by omega
      calc
        (7+(d+1)) * 7^(d+1) = (7*(7+(d+1))) * 7^d := by rw [pow_succ]; ring
        _ ≤ (8*(7+d)) * 7^d := Nat.mul_le_mul_right _ hs
        _ = 8 * ((7+d) * 7^d) := by ring
        _ ≤ 8 * (7 * 8^d) := Nat.mul_le_mul_left _ ih
        _ = 7 * 8^(d+1) := by rw [pow_succ]; ring
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 7)
  calc
    7 * (m * 7^(7*m)) ≤ (7+7*m) * 7^(7*m) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := bernoulli (7*m)

/-- The implemented finite search returns a usable geometric cutoff. -/
theorem level_limit_cutoff (m : Nat) : m * 7^(levelLimit m - 1) ≤ 8^(levelLimit m - 1) := by
  unfold levelLimit
  rw [Nat.add_sub_cancel_left]
  generalize h : (List.range (7*m+1)).find? (fun d => decide (m*7^d ≤ 8^d)) = cutoff
  cases cutoff with
  | none => exact cutoff_at_limit m
  | some d => simpa using (List.find?_some h)

/-- Charge actual reference-error supports at each depth and sum over the
depths. The local approximation bound and decomposition are hypotheses. -/
theorem rooted_support_bound {α ι : Type} [DecidableEq α] (levels : Nat)
    (nodes : Fin levels → Finset ι) (X : Fin levels → ι → Finset α)
    (errors : Finset (Finset α)) (cost : Fin levels → ι → ℚ) (C total : ℚ)
    (nonneg : 0 ≤ C) (supports : ∀ s ∈ errors, s.card = 3)
    (separate : ∀ d, (nodes d : Set ι).PairwiseDisjoint (X d))
    (decompose : total = ∑ d, ∑ i ∈ nodes d, cost d i)
    (localBound : ∀ d i, i ∈ nodes d →
      cost d i ≤ C * (errors.filter (fun s => s ⊆ X d i)).card) :
    total ≤ levels * (C * errors.card) := by
  rw [decompose]
  apply rooted_charging
  intro d
  apply level_charging (nodes d) (cost d) (fun i => (errors.filter (fun s => s ⊆ X d i)).card)
    C errors.card nonneg (localBound d)
  exact_mod_cast disjoint_error_budget (nodes d) (X d) errors 3 (by decide) (separate d) supports

private theorem pickMin_fold {α : Type} (score : α → Nat) (xs : List α) (w : α) :
    ∃ y, xs.foldl (keepLowerScore score) (some w) = some y ∧
      y ∈ w :: xs ∧ ∀ x ∈ w :: xs, score y ≤ score x := by
  induction xs generalizing w with
  | nil =>
    refine ⟨w, rfl, by simp, ?_⟩
    simp
  | cons x rest ih =>
    by_cases h : score x < score w
    · obtain ⟨y, hp, hy, hmin⟩ := ih x
      refine ⟨y, by simpa [keepLowerScore, h] using hp, by simp [hy], ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_trans (hmin x (by simp)) h.le
      · exact hmin z hz
    · obtain ⟨y, hp, hy, hmin⟩ := ih w
      refine ⟨y, by simpa [keepLowerScore, h] using hp, ?_, ?_⟩
      · rcases List.mem_cons.mp hy with hw | hr
        · exact List.mem_cons.mpr (Or.inl hw)
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr hr)))
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hmin z (by simp)
        rcases List.mem_cons.mp hz with rfl | hz
        · exact le_trans (hmin w (by simp)) (Nat.le_of_not_gt h)
        · exact hmin z (by simp [hz])

/-- The implemented scan returns a candidate and bounds its score by every
candidate's score. -/
theorem pickMin_spec {α : Type} (score : α → Nat) (xs : List α) (nonempty : xs ≠ []) :
    ∃ y, pickMin xs score = some y ∧ y ∈ xs ∧ ∀ x ∈ xs, score y ≤ score x := by
  cases xs with
  | nil => contradiction
  | cons x rest => exact pickMin_fold score rest x

/-- Transfer for the actual outgroup scan. The rooted approximation and
unanchored quartet witness arguments enter through each candidate's loss. -/
theorem quartet_scan_bound (n : Nat) (size : 4 ≤ n) (how : Method)
    (q : QuartetTable n) (spare : Fin n) (ref : LTree n)
    (labelled : ∀ a : Fin n,
      (LTree.fork (.leaf a) (rootedSolve how (anchored q a) spare n (Finset.univ.erase a))).on
        Finset.univ)
    (loss : ∀ a : Fin n,
      let errors := quartetErrors q Finset.univ ref
      let t := LTree.fork (.leaf a) (rootedSolve how (anchored q a) spare n (Finset.univ.erase a))
      quartetCost q Finset.univ t ≤
        errors.card + (n-3)*(1+how.localFactor*levelLimit (n-1)) *
          (errors.filter (fun s => a ∈ s)).card) :
    let t := quartetSolve how q spare
    t.on Finset.univ ∧ n * quartetCost q Finset.univ t ≤
      (n + 4*(n-3)*(1+how.localFactor*levelLimit (n-1))) * quartetCost q Finset.univ ref := by
  classical
  let labels : Labels n := Finset.univ
  let errors := quartetErrors q labels ref
  let family (a : Fin n) := LTree.fork (.leaf a) (rootedSolve how (anchored q a) spare n (labels.erase a))
  let score := quartetCost q labels
  let k := score ref
  let f := how.localFactor * levelLimit (n-1)
  have hlabels : labels.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hc : labels.card = n := by simp [labels]
  obtain ⟨a, ha, hva⟩ := cheap_quartet_anchor labels hlabels errors
    (fun s hs => Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1)
  rw [hc] at hva
  let e := (errors.filter (fun s => a ∈ s)).card
  change n * e ≤ 4 * k at hva
  have nlist : labels.toList.map family ≠ [] := by
    simpa using hlabels
  obtain ⟨t, hs, ht, hmin⟩ := pickMin_spec score (labels.toList.map family) nlist
  change ((pickMin (labels.toList.map family) score).getD (.leaf spare)).on labels ∧
    n * score ((pickMin (labels.toList.map family) score).getD (.leaf spare)) ≤
      (n + 4 * (n-3) * (1+f)) * k
  rw [hs, Option.getD_some]
  obtain ⟨b, _, hb⟩ := List.mem_map.mp ht
  refine ⟨hb ▸ labelled b, ?_⟩
  have hreturned : score t ≤ k + (n-3)*(1+f)*e :=
    (hmin (family a) (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩)).trans (loss a)
  have hsub : ((n - 3 : Nat) : ℚ) = (n : ℚ) - 3 := by
    rw [Nat.cast_sub (show 3 ≤ n by omega)]
    norm_num
  have hn : (4 : ℚ) ≤ n := by exact_mod_cast size
  have hr : (score t : ℚ) ≤ k + ((n : ℚ)-3)*(1+(f : ℚ))*(e : ℚ) := by
    rw [← hsub]
    exact_mod_cast hreturned
  have h := anchor_transfer n k e f (score t) hn (by positivity) (by exact_mod_cast hva) hr
  rw [← hsub] at h
  exact_mod_cast h

end QuartetLog
