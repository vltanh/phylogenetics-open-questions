module

public import OPR.CutDefs
public import OPR.Claims

@[expose] public section

namespace OPR

variable {α : Type} [DecidableEq α]

private theorem clause_test {vars : List α} {e : Edge α}
    (hu : e.u ∈ vars) (hv : e.v ∈ vars) (a : α → Bool) :
    clauseTrue vars (edgeClause e) a = ((a e.u == e.sign) || (a e.v == e.sign)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [clauseTrue, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨v, _, ht⟩
    by_cases h : v ∈ support e
    · simp [edgeClause, h] at ht
      simp [support] at h
      rcases h with rfl | rfl
      · exact Or.inl ht
      · exact Or.inr ht
    · simp [edgeClause, h] at ht
  · rintro (h|h)
    · exact ⟨e.u, hu, by simp [edgeClause, support, h]⟩
    · exact ⟨e.v, hv, by simp [edgeClause, support, h]⟩

omit [DecidableEq α] in
private theorem sum_split (vars : List α) (f g : α → Nat) :
    (vars.map (fun v => f v + g v)).sum =
      (vars.map f).sum + (vars.map g).sum := by
  induction vars with
  | nil => rfl
  | cons v vs ih => simp [ih, Nat.add_assoc, Nat.add_left_comm]

private theorem sum_at (vars : List α) (hn : vars.Nodup) (x : α)
    (f : α → Nat) :
    (vars.map (fun w => if w = x then f w else 0)).sum =
      if x ∈ vars then f x else 0 := by
  induction vars with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨hv, h⟩ := List.nodup_cons.mp hn
    by_cases he : v = x
    · subst v
      simp [ih h, hv]
    · simp [ih h, he, Ne.symm he]

private theorem count_incidence (vars : List α) (hn : vars.Nodup)
    (e : Edge α) (h : e.u ∈ vars ∧ e.v ∈ vars ∧ e.u ≠ e.v) (a : α → Bool) :
    (vars.map (fun v => if atSign v (!a v) e then 1 else 0)).sum =
      2 * (if clauseTrue vars (edgeClause e) a then 0 else 1) +
        (if a e.u != a e.v then 1 else 0) := by
  let f (v : α) := if e.sign = !a v then 1 else 0
  have hsplit : (fun v => if atSign v (!a v) e then 1 else 0) =
      (fun v => (if v = e.u then f v else 0) + (if v = e.v then f v else 0)) := by
    funext v
    by_cases hu : v = e.u
    · subst v
      simp [atSign, support, h.2.2, f]
    · simp [atSign, support, hu, f]
      by_cases hv : v = e.v <;> simp [hv]
  rw [hsplit, sum_split, sum_at vars hn e.u f, sum_at vars hn e.v f,
    ite_eq_left h.1, ite_eq_left h.2.1, clause_test h.1 h.2.1]
  unfold f
  cases e.sign <;> cases a e.u <;> cases a e.v <;> rfl

private theorem count_misses (vars : List α) (hn : vars.Nodup)
    (edges : List (Edge α))
    (h : ∀ e ∈ edges, e.u ∈ vars ∧ e.v ∈ vars ∧ e.u ≠ e.v) (a : α → Bool) :
    (vars.map (fun v => (edges.filter (atSign v (!a v))).length)).sum =
      2 * booleanUnsatisfied vars (cutClauses edges) a + cutSize edges a := by
  induction edges with
  | nil =>
    simp [cutClauses, booleanUnsatisfied, cutSize]
  | cons e es ih =>
    have ht := ih (fun f hf => h f (by simp [hf]))
    have he := count_incidence vars hn e (h e (by simp)) a
    have step (v : α) : ((e :: es).filter (atSign v (!a v))).length =
        (if atSign v (!a v) e then 1 else 0) + (es.filter (atSign v (!a v))).length := by
      cases hb : atSign v (!a v) e <;> simp [hb, Nat.add_comm]
    simp only [step]
    rw [sum_split, he, ht]
    simp only [cutClauses, booleanUnsatisfied, cutSize, List.map_cons, List.sum_cons,
      List.filter_cons]
    cases b : (a e.u != a e.v) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

omit [DecidableEq α] in
private theorem sum_constant (xs : List α) (f : α → Nat) (c : Nat)
    (h : ∀ v ∈ xs, f v = c) : (xs.map f).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons, List.sum_cons, h _ (by simp), ih (fun w hw => h w (by simp [hw]))]
    simp [Nat.succ_mul, Nat.add_comm]

/-- `lem:double` Counting false literal incidences yields the cut identity. -/
theorem cut_balance (vars : List α) (edges : List (Edge α)) (g : SignedGraph vars edges)
    (a : α → Bool) :
    2 * booleanUnsatisfied vars (cutClauses edges) a + cutSize edges a = 2 * vars.length := by
  rw [← count_misses vars g.vertices edges g.valid a, Nat.mul_comm 2]
  exact sum_constant vars _ 2 fun v hv => g.degree v hv _

private theorem constant_counts (vars : List α) (edges : List (Edge α))
    (h : ∀ e ∈ edges, e.u ∈ vars ∧ e.v ∈ vars ∧ e.u ≠ e.v) :
    booleanUnsatisfied vars (cutClauses edges) (fun _ => false) +
    booleanUnsatisfied vars (cutClauses edges) (fun _ => true) = edges.length := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    have ht := ih fun f hf => h f (by simp [hf])
    obtain ⟨hu,hv,_⟩ := h e (by simp)
    simp only [cutClauses, booleanUnsatisfied, List.map_cons, List.sum_cons, List.length_cons,
      clause_test hu hv] at ht ⊢
    cases e.sign <;> simp at ht ⊢ <;> omega

/-- `lem:double` Each graph vertex contributes two edges to the total edge count. -/
theorem edge_count (vars : List α) (edges : List (Edge α)) (g : SignedGraph vars edges) :
    edges.length = 2 * vars.length := by
  have hf := cut_balance vars edges g fun _ => false
  have ht := cut_balance vars edges g fun _ => true
  simp [cutSize] at hf ht
  have h := constant_counts vars edges g.valid
  omega

/-- `lem:double` The clause of every edge uses exactly its endpoints. -/
theorem edge_size (vars : List α) (edges : List (Edge α)) (g : SignedGraph vars edges)
    (e : Edge α) (he : e ∈ edges) : clauseSize vars (edgeClause e) = 2 := by
  obtain ⟨hu, hv, hne⟩ := g.valid e he
  let vs := vars.filter (fun v => (edgeClause e v).isSome)
  have h : vs.toFinset = support e := by
    ext v
    simp only [vs, List.mem_toFinset, List.mem_filter, edgeClause]
    by_cases hm : v ∈ support e
    · have hvars : v ∈ vars := by
        simp [support] at hm
        rcases hm with rfl | rfl <;> assumption
      simp [hm, hvars]
    · simp [hm]
  change vs.length = 2
  have hn : vs.Nodup := g.vertices.filter _
  rw [← List.toFinset_card_of_nodup hn, h]
  exact Finset.card_pair hne

/-- `lem:double` The signed graph has an explicit baseline. -/
theorem cut_base (vars : List α) (edges : List (Edge α)) (g : SignedGraph vars edges) :
    profileBase vars (cutClauses edges) = (2 * vars.length) * (2 * vars.length - 2) := by
  have h : (cutClauses edges).length = 2 * vars.length := by
    simp [cutClauses, edge_count vars edges g]
  unfold profileBase
  refine (sum_constant _ _ (2 * vars.length - 2) ?_).trans (by rw [h])
  intro c hc
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
  rw [baseCost_formula, edge_size vars edges g e he]

/-- `thm:cut` The cut threshold is equivalent to a precise refinement budget. -/
theorem cut_reduction (vars : List α) (edges : List (Edge α)) (g : SignedGraph vars edges)
    (k : Nat) (hk : k ≤ 2 * vars.length) :
    (∃ a : α → Bool, k ≤ cutSize edges a) ↔
      OPRFeasible vars (cutClauses edges)
        ((2 * vars.length) * (2 * vars.length - 2) + (2 * vars.length - k) / 2) := by
  rw [← cut_base vars edges g, ← full_reduction vars g.vertices]
  apply exists_congr
  intro a
  have h := cut_balance vars edges g a
  omega

/-- `lem:double` Every graph site is balanced at distance four from the mixed site. -/
theorem cut_sparse (vars : List α) (edges : List (Edge α)) (g : SignedGraph vars edges)
    (c : Clause α) (hc : c ∈ cutClauses edges) :
    (∀ b, ((skeleton vars).leaves.map (character c)).count b = 2 * vars.length + 1) ∧
      siteDistance vars (character c) = 4 := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
  obtain ⟨hb, hd⟩ := sparse_balanced_data vars (edgeClause e)
  rw [edge_size vars edges g e he] at hd
  exact ⟨hb,hd⟩

end OPR
