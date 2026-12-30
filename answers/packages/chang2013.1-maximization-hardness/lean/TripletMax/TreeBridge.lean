module

public import TripletMax.Defs
public import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace TripletMax

/-- `lem:addresses` A multi-label LCA is distinct from each included leaf. -/
theorem lca_nontrivial_ne_leaf (t : Tree) (ht : WellFormed t)
    (A : Finset ℕ) (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A)
    (hab : a ≠ b) (hA : A ⊆ leaves t) : lca t A ≠ lca t {a} := by
  induction t generalizing A a b with
  | leaf x =>
      have hax : a = x := by simpa [leaves] using hA ha
      have hbx : b = x := by simpa [leaves] using hA hb
      exact False.elim (hab (hax.trans hbx.symm))
  | fork l r ihl ihr =>
      rcases ht with ⟨hl, hr, hd⟩
      by_cases hAL : A ⊆ leaves l
      · have haL : a ∈ leaves l := hAL ha
        simpa [lca, hAL, Finset.singleton_subset_iff, haL] using
          ihl hl A a b ha hb hab hAL
      · by_cases hAR : A ⊆ leaves r
        · have haR : a ∈ leaves r := hAR ha
          have haL : a ∉ leaves l := fun h => (Finset.disjoint_left.mp hd) h haR
          simpa [lca, hAL, hAR, Finset.singleton_subset_iff, haL, haR] using
            ihr hr A a b ha hb hab hAR
        · have haLR : a ∈ leaves l ∨ a ∈ leaves r := by
            simpa [leaves] using hA ha
          by_cases haL : a ∈ leaves l
          · simp [lca, hAL, hAR, Finset.singleton_subset_iff, haL]
          · have haR : a ∈ leaves r := haLR.resolve_left haL
            simp [lca, hAL, hAR, Finset.singleton_subset_iff, haL, haR]

/-- `lem:addresses` Exactly one pair has an LCA below the triplet root. -/
theorem lca_trichotomy (t : Tree) (ht : WellFormed t) (a b c : ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ leaves t) (hb : b ∈ leaves t) (hc : c ∈ leaves t) :
    LcaTrichotomy (lca t {a, b}) (lca t {a, c})
      (lca t {b, c}) (lca t {a, b, c}) := by
  induction t generalizing a b c with
  | leaf x =>
      have hax : a = x := by simpa [leaves] using ha
      have hbx : b = x := by simpa [leaves] using hb
      exact False.elim (hab (hax.trans hbx.symm))
  | fork l r ihl ihr =>
      rcases ht with ⟨hl, hr, hd⟩
      have side (x : ℕ) (hx : x ∈ leaves (.fork l r)) :
          x ∈ leaves r ↔ x ∉ leaves l := by
        constructor
        · intro hxR hxL
          exact (Finset.disjoint_left.mp hd) hxL hxR
        · intro hxL
          exact (show x ∈ leaves l ∨ x ∈ leaves r by simpa [leaves] using hx).resolve_left hxL
      have haR := side a ha
      have hbR := side b hb
      have hcR := side c hc
      by_cases hL : a ∈ leaves l ∧ b ∈ leaves l ∧ c ∈ leaves l
      · rcases hL with ⟨haL, hbL, hcL⟩
        simpa [LcaTrichotomy, lca, Finset.insert_subset_iff, haL, hbL, hcL] using
          ihl hl a b c hab hac hbc haL hbL hcL
      · by_cases hR : a ∈ leaves r ∧ b ∈ leaves r ∧ c ∈ leaves r
        · rcases hR with ⟨har, hbr, hcr⟩
          have hal := haR.mp har
          have hbl := hbR.mp hbr
          have hcl := hcR.mp hcr
          simpa [LcaTrichotomy, lca, Finset.insert_subset_iff,
            hal, hbl, hcl, har, hbr, hcr] using ihr hr a b c hab hac hbc har hbr hcr
        · by_cases hal : a ∈ leaves l <;>
            by_cases hbl : b ∈ leaves l <;>
            by_cases hcl : c ∈ leaves l <;>
            simp_all [LcaTrichotomy, lca, Finset.insert_subset_iff]

theorem dup_eq_root (t : Tree) (q : Triple) (r : Resolution)
    (ht : WellFormed t) (hq : q.labels ⊆ leaves t) :
    dup t q r = if lca t (cherry q r) = lca t q.labels then 1 else 0 := by
  have ha : q.a ∈ leaves t := hq (by simp [Triple.labels])
  have hb : q.b ∈ leaves t := hq (by simp [Triple.labels])
  have hc : q.c ∈ leaves t := hq (by simp [Triple.labels])
  have hab : q.a ≠ q.b := ne_of_lt q.hab
  have hbc : q.b ≠ q.c := ne_of_lt q.hbc
  have hac : q.a ≠ q.c := ne_of_lt (lt_trans q.hab q.hbc)
  have habA := lca_nontrivial_ne_leaf t ht {q.a, q.b} q.a q.b
    (by simp) (by simp) hab (by rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨ha, hb⟩)
  have habB := lca_nontrivial_ne_leaf t ht {q.a, q.b} q.b q.a
    (by simp) (by simp) hab.symm (by rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨ha, hb⟩)
  have hacA := lca_nontrivial_ne_leaf t ht {q.a, q.c} q.a q.c
    (by simp) (by simp) hac (by rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨ha, hc⟩)
  have hacC := lca_nontrivial_ne_leaf t ht {q.a, q.c} q.c q.a
    (by simp) (by simp) hac.symm (by rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨ha, hc⟩)
  have hbcB := lca_nontrivial_ne_leaf t ht {q.b, q.c} q.b q.c
    (by simp) (by simp) hbc (by rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hb, hc⟩)
  have hbcC := lca_nontrivial_ne_leaf t ht {q.b, q.c} q.c q.b
    (by simp) (by simp) hbc.symm (by rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hb, hc⟩)
  have hrootA := lca_nontrivial_ne_leaf t ht q.labels q.a q.b
    (by simp [Triple.labels]) (by simp [Triple.labels]) hab hq
  have hrootB := lca_nontrivial_ne_leaf t ht q.labels q.b q.c
    (by simp [Triple.labels]) (by simp [Triple.labels]) hbc hq
  have hrootC := lca_nontrivial_ne_leaf t ht q.labels q.c q.a
    (by simp [Triple.labels]) (by simp [Triple.labels]) hac.symm hq
  cases r <;> simp [dup, cherry, cherryFirst, cherrySecond, outgroup,
    habA, habB, hacA, hacC, hbcB, hbcC, hrootA, hrootB, hrootC, eq_comm] <;> split_ifs <;> simp_all [eq_comm]

/-- `lem:triplet` The LCA duplication score is the disagreement bit. -/
theorem dup_eq_mismatch (t : Tree) (q : Triple) (r : Resolution)
    (ht : WellFormed t) (hq : q.labels ⊆ leaves t) :
    dup t q r = if r = induced t q then 0 else 1 := by
  rw [dup_eq_root t q r ht hq]
  have ha : q.a ∈ leaves t := hq (by simp [Triple.labels])
  have hb : q.b ∈ leaves t := hq (by simp [Triple.labels])
  have hc : q.c ∈ leaves t := hq (by simp [Triple.labels])
  have h := lca_trichotomy t ht q.a q.b q.c (ne_of_lt q.hab)
    (ne_of_lt (lt_trans q.hab q.hbc)) (ne_of_lt q.hbc) ha hb hc
  rcases h with h | h | h
  all_goals
    rcases h with ⟨h₁, h₂, h₃⟩
    cases r <;> simp_all [cherry, induced, Triple.labels]

/-- `lem:triplet` Rooted RF on named triplets. -/
theorem tinyRF_eq (r s : Resolution) : tinyRF r s = if r = s then 0 else 2 := by
  cases r <;> cases s <;> decide

/-- `lem:triplet` RF is twice the duplication score on a triplet. -/
theorem rf_eq_twice_dup (t : Tree) (q : Triple) (r : Resolution)
    (ht : WellFormed t) (hq : q.labels ⊆ leaves t) :
    rf t q r = 2 * dup t q r := by
  rw [dup_eq_mismatch t q r ht hq]
  unfold rf
  rw [tinyRF_eq]
  split_ifs <;> rfl

end TripletMax
