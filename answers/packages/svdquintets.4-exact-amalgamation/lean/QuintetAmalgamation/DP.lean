module

public import QuintetAmalgamation.Locality

@[expose] public section

open scoped NNReal

/-!
Exact constrained cluster dynamic programming. `⊥` means infeasible and is
strictly below every actual NNReal score, including zero. The proof constructs
an attaining binary tree and separately proves dominance over every feasible
tree. It does not assume optimality or assume that the cluster family is closed.
-/
namespace QuintetAmalgamation

variable {α ι : Type*} [DecidableEq α]

/-- Every represented nonempty subtree must belong to the admissible family.
Distinct taxon labels are enforced by disjoint child leaf sets. -/

theorem allowed_ne_empty {C : Finset (Finset α)} {t : Tree α} (h : Allowed C t) :
    t ≠ .empty := by
  intro he
  subst t
  exact h

theorem allowed_good {C : Finset (Finset α)} {t : Tree α} (h : Allowed C t) :
    t.Good := by
  induction t with
  | empty => exact False.elim h
  | leaf a => exact Tree.good_leaf a
  | fork l r ihl ihr =>
      exact (Tree.good_fork_iff l r).mpr
        ⟨ihl h.1, ihr h.2.1, allowed_ne_empty h.1, allowed_ne_empty h.2.1, h.2.2.1⟩

theorem allowed_cluster {C : Finset (Finset α)} {t : Tree α} (h : Allowed C t) :
    t.leaves ∈ C := by
  cases t with
  | empty => exact False.elim h
  | leaf a => exact h
  | fork l r => exact h.2.2.2

noncomputable section

/-- Every non-bottom entry has an actual attaining tree, at every fuel value. -/
theorem dp_attained (C : Finset (Finset α)) (W : Finset α → Finset α → ℝ≥0)
    (fuel : ℕ) (A : Finset α) (h : dp C W fuel A ≠ ⊥) :
    ∃ t : Tree α, Allowed C t ∧ t.leaves = A ∧
      (t.score W : WithBot ℝ≥0) = dp C W fuel A := by
  induction fuel generalizing A with
  | zero => exact False.elim (h rfl)
  | succ fuel ih =>
      by_cases hA : A ∈ C
      · by_cases hc : A.card = 1
        · rcases Finset.card_eq_one.mp hc with ⟨a, ha⟩
          refine ⟨.leaf a, ?_, ?_, ?_⟩
          · simpa [Allowed, ha] using hA
          · exact ha.symm
          · simp [Tree.score, dp, hA, hc]
        · have hs : (splits A).sup (fun B =>
              dp C W fuel B + dp C W fuel (A \ B) +
                (W B (A \ B) : WithBot ℝ≥0)) ≠ ⊥ := by
            simpa [dp, hA, hc] using h
          have hne : (splits A).Nonempty := by
            by_contra he
            have hz : splits A = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
            simp [hz] at hs
          rcases Finset.exists_mem_eq_sup (splits A) hne (fun B =>
              dp C W fuel B + dp C W fuel (A \ B) +
                (W B (A \ B) : WithBot ℝ≥0)) with ⟨B, hB, hmax⟩
          have hv : dp C W fuel B + dp C W fuel (A \ B) +
              (W B (A \ B) : WithBot ℝ≥0) ≠ ⊥ := by
            rw [← hmax]
            exact hs
          have hboth := WithBot.add_ne_bot.mp (WithBot.add_ne_bot.mp hv).1
          rcases ih B hboth.1 with ⟨l, hl, hlA, hlscore⟩
          rcases ih (A \ B) hboth.2 with ⟨r, hr, hrA, hrscore⟩
          have hsub := (mem_splits.mp hB).1
          have hu : l.leaves ∪ r.leaves = A := by
            rw [hlA, hrA]
            exact Finset.union_sdiff_of_subset hsub
          have hd : Disjoint l.leaves r.leaves := by
            rw [hlA, hrA]
            apply Finset.disjoint_left.mpr
            intro a ha hb
            exact (Finset.mem_sdiff.mp hb).2 ha
          refine ⟨.fork l r, ⟨hl, hr, hd, by simpa [hu] using hA⟩, hu, ?_⟩
          simp only [Tree.score, WithBot.coe_add, hlscore, hrscore, hlA, hrA]
          rw [dp, if_pos hA, if_neg hc]
          exact hmax.symm
      · simp [dp, hA] at h

/-- A feasible tree cannot beat its sufficiently deep dynamic-program entry. -/
theorem dp_dominates (C : Finset (Finset α)) (W : Finset α → Finset α → ℝ≥0)
    (fuel : ℕ) (t : Tree α) (ht : Allowed C t) (hs : t.size ≤ fuel) :
    (t.score W : WithBot ℝ≥0) ≤ dp C W fuel t.leaves := by
  induction fuel generalizing t with
  | zero =>
      have hp := Tree.size_pos (allowed_good ht).1 (allowed_ne_empty ht)
      omega
  | succ fuel ih =>
      cases t with
      | empty => exact False.elim ht
      | leaf a => simp [dp, Tree.leaves, Tree.score, show {a} ∈ C from ht]
      | fork l r =>
          have hg := allowed_good ht
          have hl := ht.1
          have hr := ht.2.1
          have hpl := Tree.size_pos (allowed_good hl).1 (allowed_ne_empty hl)
          have hpr := Tree.size_pos (allowed_good hr).1 (allowed_ne_empty hr)
          have hsl : l.size ≤ fuel := by simp only [Tree.size] at hs; omega
          have hsr : r.size ≤ fuel := by simp only [Tree.size] at hs; omega
          have hc : (Tree.fork l r).leaves.card ≠ 1 := by
            rw [Tree.good_card hg]
            simp only [Tree.size]
            omega
          rw [dp, if_pos (allowed_cluster ht), if_neg hc]
          apply Finset.le_sup_of_le (fork_left_mem_splits hg)
          rw [Tree.leaves_fork_sdiff_left hg]
          simp only [Tree.score, WithBot.coe_add]
          exact add_le_add (add_le_add (ih l hl hsl) (ih r hr hsr)) le_rfl

/-- Exact feasibility, including cluster families with missing subproblems. -/
theorem dp_feasible_iff (C : Finset (Finset α)) (W : Finset α → Finset α → ℝ≥0)
    (fuel : ℕ) (A : Finset α) (hsize : A.card ≤ fuel) :
    dp C W fuel A ≠ ⊥ ↔ ∃ t : QuintetAmalgamation.Tree α, Allowed C t ∧ t.leaves = A := by
  constructor
  · intro h
    rcases dp_attained C W fuel A h with ⟨t, ht, hA, hs⟩
    exact ⟨t, ht, hA⟩
  · rintro ⟨t, ht, hA⟩ hb
    have hs : t.size ≤ fuel := by
      rw [← Tree.good_card (allowed_good ht), hA]
      exact hsize
    have hd := dp_dominates C W fuel t ht hs
    rw [hA, hb] at hd
    exact WithBot.not_coe_le_bot _ hd

/-- Exact constrained optimization with an attained output and all competitors.
No maximizer or global optimality hypothesis occurs in this theorem. -/
theorem dp_optimal (C : Finset (Finset α)) (W : Finset α → Finset α → ℝ≥0)
    (fuel : ℕ) (A : Finset α) (hsize : A.card ≤ fuel) (h : dp C W fuel A ≠ ⊥) :
    ∃ t : QuintetAmalgamation.Tree α, Allowed C t ∧ t.leaves = A ∧
      (t.score W : WithBot ℝ≥0) = dp C W fuel A ∧
      ∀ u : QuintetAmalgamation.Tree α, Allowed C u → u.leaves = A → u.score W ≤ t.score W := by
  rcases dp_attained C W fuel A h with ⟨t, ht, hA, hscore⟩
  refine ⟨t, ht, hA, hscore, ?_⟩
  intro u hu huA
  have hs : u.size ≤ fuel := by
    rw [← Tree.good_card (allowed_good hu), huA]
    exact hsize
  apply WithBot.coe_le_coe.mp
  rw [hscore]
  simpa [huA] using dp_dominates C W fuel u hu hs

/-- End-to-end constrained optimization of intact displayed quintets, with an
anchor tip restored to every output. All input-validity hypotheses are explicit. -/
theorem anchored_dp_optimal [Fintype ι]
    (C : Finset (Finset α)) (pick : ι → α → Option Five) (w : ι → ℝ≥0)
    (anchor : α) (A : Finset α) (fuel : ℕ)
    (ha : anchor ∉ A) (hinj : ∀ i, SelectorInjective (pick i))
    (hfull : ∀ i, selectSet (pick i) ({anchor} ∪ A) = Finset.univ)
    (hsize : A.card ≤ fuel) (h : dp C (quintetWeight pick w) fuel A ≠ ⊥) :
    ∃ t : QuintetAmalgamation.Tree α, Allowed C t ∧ t.leaves = A ∧
      (t.score (quintetWeight pick w) : WithBot ℝ≥0) =
        dp C (quintetWeight pick w) fuel A ∧
      ∀ u : QuintetAmalgamation.Tree α, Allowed C u → u.leaves = A →
        displayScore pick w (Tree.fork (.leaf anchor) u) ≤
          displayScore pick w (Tree.fork (.leaf anchor) t) := by
  rcases dp_optimal C (quintetWeight pick w) fuel A hsize h with
    ⟨t, ht, htA, hscore, hmax⟩
  refine ⟨t, ht, htA, hscore, ?_⟩
  intro u hu huA
  have hts := anchored_score_of_valid pick w anchor A t
    (allowed_good ht) (allowed_ne_empty ht) htA ha hinj hfull
  have hus := anchored_score_of_valid pick w anchor A u
    (allowed_good hu) (allowed_ne_empty hu) huA ha hinj hfull
  rw [← hus, ← hts]
  exact hmax u hu huA

end
end QuintetAmalgamation
