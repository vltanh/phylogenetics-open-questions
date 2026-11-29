module
public import F81Alignment.Expansion
@[expose] public section
noncomputable section
namespace F81Alignment
variable {τ σ : Type} [Fintype σ] [DecidableEq σ]

@[simp] theorem seen_leaf (c : τ → Option σ) (i : τ) :
    seen c (.leaf i) = singletonObservation (c i) := by
  cases h : c i <;> simp [seen, Tree.leaves, singletonObservation, h]
@[simp] theorem seen_fork (c : τ → Option σ) (l r : Tree τ) :
    seen c (.fork l r) = seen c l ∪ seen c r := by
  simp [seen, Tree.leaves]
@[simp] theorem seen_edge (c : τ → Option σ) (p : ℝ) (t : Tree τ) :
    seen c (.edge p t) = seen c t := rfl

@[simp] theorem zero_valid (t : Tree τ) : t.zero.Valid := by
  induction t with
  | leaf i => trivial
  | fork l r il ir => exact ⟨il, ir⟩
  | edge p t ih => exact ⟨by norm_num, by norm_num, ih⟩

@[simp] theorem zero_leaves (t : Tree τ) : t.zero.leaves = t.leaves := by
  induction t <;> simp_all [Tree.zero, Tree.leaves]

/-- Entirely gapped columns contribute exactly one, for every parameter choice. -/
theorem conditional_allgap (π : Stationary σ) (t : Tree τ) (a : σ) :
    conditional π (fun _ => none) t a = 1 := by
  induction t generalizing a with
  | leaf i => simp [conditional]
  | fork l r il ir => simp [conditional, il, ir]
  | edge p t ih =>
      simp only [conditional, ih, mul_one, π.total]
      ring

theorem site_allgap (π : Stationary σ) (t : Tree τ) :
    siteLikelihood π (fun _ => none) t = 1 := by
  simp [siteLikelihood, conditional_allgap, π.total]

theorem trim_cons_of_pos (c : τ → Option σ) (A : Alignment τ σ)
    (h : ObservedColumn c) : trim (c :: A) = c :: trim A := by
  classical
  simp [trim, h]

theorem trim_cons_of_neg (c : τ → Option σ) (A : Alignment τ σ)
    (h : ¬ ObservedColumn c) : trim (c :: A) = trim A := by
  classical
  simp [trim, h]

theorem trim_has_no_allgap (A : Alignment τ σ) : HasNoAllGapColumns (trim A) := by
  classical
  intro c hc
  have h : c ∈ A ∧ ObservedColumn c := by simpa [trim] using hc
  exact h.2

theorem trim_preserves_rows (A : Alignment τ σ) (i : τ) :
    row (trim A) i = row A i := by
  classical
  unfold row trim
  rw [List.filterMap_filter]
  congr 1
  funext c
  by_cases hc : ObservedColumn c
  · simp [hc]
  · have hnone : c i = none := by
      by_contra h
      exact hc ⟨i, h⟩
    simp [hc, hnone]

/-- Removing entirely gapped columns preserves the exact likelihood, on every tree. -/
theorem trim_preserves_likelihood (π : Stationary σ) (A : Alignment τ σ) (t : Tree τ) :
    likelihood π (trim A) t = likelihood π A t := by
  classical
  induction A with
  | nil => rfl
  | cons c A ih =>
      by_cases hc : ObservedColumn c
      · rw [trim_cons_of_pos c A hc]
        simp only [likelihood, List.map_cons, List.prod_cons] at ih ⊢
        rw [ih]
      · rw [trim_cons_of_neg c A hc, ih]
        have hnone : c = fun _ => none := by
          funext i
          by_contra h
          exact hc ⟨i, h⟩
        change likelihood π A t = siteLikelihood π c t * likelihood π A t
        rw [hnone, site_allgap, one_mul]

theorem zero_conditional (π : Stationary σ) (c : τ → Option σ) (t : Tree τ) (a : σ) :
    conditional π c t.zero a = matchingWeight (seen c t) a := by
  induction t with
  | leaf i => cases h : c i <;>
      simp [Tree.zero, conditional, seen_leaf, singletonObservation, matchingWeight, h]
  | fork l r il ir => simp [Tree.zero, conditional, il, ir, matches_union]
  | edge p t ih => simpa [Tree.zero, conditional] using ih

theorem zero_site (π : Stationary σ) (c : τ → Option σ) (t : Tree τ) :
    siteLikelihood π c t.zero = clusterProb π (seen c t) := by
  simp [siteLikelihood, zero_conditional, clusterProb]

theorem mem_seen (c : τ → Option σ) (t : Tree τ) (a : σ) :
    a ∈ seen c t ↔ ∃ i ∈ t.leaves, c i = some a := by
  simp [seen, List.mem_filterMap]

def isolate (c : τ → Option σ) (a : σ) : τ → Option σ :=
  fun i => if c i = some a then some a else none

theorem seen_isolate (c : τ → Option σ) (t : Tree τ) (a : σ) :
    seen (isolate c a) t = if a ∈ seen c t then {a} else ∅ := by
  ext b
  rw [mem_seen]
  by_cases ha : a ∈ seen c t
  · simp only [ha, if_true, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, hb⟩
      unfold isolate at hb
      split_ifs at hb with hc
      · exact (Option.some.inj hb).symm
      · contradiction
    · intro hb
      subst b
      obtain ⟨i, hi, hc⟩ := (mem_seen c t a).mp ha
      exact ⟨i, hi, by simp [isolate, hc]⟩
  · simp only [ha, if_false, Finset.notMem_empty, iff_false]
    rintro ⟨i, hi, hb⟩
    unfold isolate at hb
    split_ifs at hb with hc
    · exact ha ((mem_seen c t a).mpr ⟨i, hi, hc⟩)
    · contradiction

theorem zero_isolate (π : Stationary σ) (c : τ → Option σ) (t : Tree τ) (a : σ) :
    siteLikelihood π (isolate c a) t.zero = if a ∈ seen c t then π.prob a else 1 := by
  rw [zero_site, seen_isolate]
  split_ifs <;> simp

theorem splitColumn_score (π : Stationary σ) (alphabet : List σ)
    (hn : alphabet.Nodup) (ha : ∀ a, a ∈ alphabet)
    (c : τ → Option σ) (t : Tree τ) :
    likelihood π (splitColumn alphabet c) t.zero = splitBound π c t := by
  have henum : alphabet.toFinset = Finset.univ := by ext a; simp [ha a]
  simp only [likelihood, splitColumn, List.map_map]
  change (alphabet.map (fun a => siteLikelihood π (isolate c a) t.zero)).prod = _
  simp_rw [zero_isolate]
  rw [← List.prod_toFinset _ hn, henum]
  simp [splitBound, Finset.prod_ite]

theorem filterMap_isolate (alphabet : List σ) (hn : alphabet.Nodup) (a : σ) :
    alphabet.filterMap (fun b => if a = b then some b else none) =
      if a ∈ alphabet then [a] else [] := by
  induction alphabet with
  | nil => simp
  | cons b l ih =>
      have hn' := List.nodup_cons.mp hn
      by_cases hab : a = b
      · subst a; simp [hn'.1, ih hn'.2]
      · simp [hab, ih hn'.2]

theorem splitColumn_row (alphabet : List σ) (hn : alphabet.Nodup)
    (ha : ∀ a, a ∈ alphabet) (c : τ → Option σ) (i : τ) :
    row (splitColumn alphabet c) i = (c i).toList := by
  simp only [row, splitColumn, List.filterMap_map]
  cases h : c i with
  | none => simp [h]
  | some a => simpa [h, ha a] using filterMap_isolate alphabet hn a

theorem split_preserves_rows (alphabet : List σ) (hn : alphabet.Nodup)
    (ha : ∀ a, a ∈ alphabet) (A : Alignment τ σ) (i : τ) :
    row (split alphabet A) i = row A i := by
  induction A with
  | nil => rfl
  | cons c A ih =>
      simp only [split, List.flatMap_cons, row, List.filterMap_append,
        List.filterMap_cons]
      rw [show (splitColumn alphabet c).filterMap (fun c => c i) = (c i).toList from
        splitColumn_row alphabet hn ha c i]
      change (c i).toList ++ row (split alphabet A) i = _
      rw [ih]
      cases c i <;> rfl

theorem splitting_dominates (π : Stationary σ) (alphabet : List σ)
    (hn : alphabet.Nodup) (ha : ∀ a, a ∈ alphabet)
    (A : Alignment τ σ) (t : Tree τ) (ht : t.Valid) :
    likelihood π A t ≤ likelihood π (split alphabet A) t.zero := by
  induction A with
  | nil => simp [likelihood, split]
  | cons c A ih =>
      simp only [likelihood, List.map_cons, List.prod_cons, split, List.flatMap_cons,
        List.map_append, List.prod_append]
      change siteLikelihood π c t * likelihood π A t ≤
        likelihood π (splitColumn alphabet c) t.zero * likelihood π (split alphabet A) t.zero
      rw [splitColumn_score π alphabet hn ha]
      apply mul_le_mul (site_split_bound π c t ht) ih
      · apply List.prod_nonneg
        intro x hx
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
        exact site_nonneg π c t ht
      · exact Finset.prod_nonneg (fun a _ => π.nonneg a)

theorem seen_eq_of_covers (c : τ → Option σ) (t u : Tree τ)
    (ht : Covers t) (hu : Covers u) : seen c t = seen c u := by
  ext a
  simp only [mem_seen]
  constructor <;> rintro ⟨i, _, hi⟩
  · exact ⟨i, hu i, hi⟩
  · exact ⟨i, ht i, hi⟩

theorem zero_score_independent (π : Stationary σ) (A : Alignment τ σ) (t u : Tree τ)
    (ht : Covers t) (hu : Covers u) : likelihood π A t.zero = likelihood π A u.zero := by
  unfold likelihood
  congr 1
  apply List.map_congr_left
  intro c _
  rw [zero_site, zero_site, seen_eq_of_covers c t u ht hu]

/-- Any fitted alignment on any topology is dominated on every other topology by the
same explicit state-split alignment, at zero edge lengths. -/
theorem universal_domination (π : Stationary σ) (alphabet : List σ)
    (hn : alphabet.Nodup) (ha : ∀ a, a ∈ alphabet)
    (A : Alignment τ σ) (t u : Tree τ) (ht : t.Valid)
    (hct : Covers t) (hcu : Covers u) :
    (∀ i, row (split alphabet A) i = row A i) ∧
      likelihood π A t ≤ likelihood π (split alphabet A) u.zero := by
  refine ⟨split_preserves_rows alphabet hn ha A, ?_⟩
  rw [← zero_score_independent π (split alphabet A) t u hct hcu]
  exact splitting_dominates π alphabet hn ha A t ht
/-- The dominating target is a conventional alignment with no entirely gapped columns. -/
theorem trimmed_universal_domination (π : Stationary σ) (alphabet : List σ)
    (hn : alphabet.Nodup) (ha : ∀ a, a ∈ alphabet)
    (A : Alignment τ σ) (t u : Tree τ) (ht : t.Valid)
    (hct : Covers t) (hcu : Covers u) :
    HasNoAllGapColumns (trim (split alphabet A)) ∧
      (∀ i, row (trim (split alphabet A)) i = row A i) ∧
      likelihood π A t ≤ likelihood π (trim (split alphabet A)) u.zero := by
  have h := universal_domination π alphabet hn ha A t u ht hct hcu
  refine ⟨trim_has_no_allgap _, ?_, ?_⟩
  · intro i
    exact (trim_preserves_rows _ i).trans (h.1 i)
  · rw [trim_preserves_likelihood]
    exact h.2

end F81Alignment
